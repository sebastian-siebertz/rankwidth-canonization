module

public import Rankwidth.MarkerOrders

/-! Running the sweep with the individual atoms as tests. A leaf
containing x has to pass the test {x}, so it is exactly {x}. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}

def Listings.all (F : Finset (Finset D)) : Listings D F where
  orders := allOrders F
  live := ⟨F.toList,mem_allOrders.mpr ⟨nodup_toList _,toList_toFinset _⟩⟩
  full := fun _ m => (mem_allOrders.mp m).2

def points (S : Finset D) := S.image (fun i => {i} : D → Finset D)

theorem points_map (p : D ≃ E) (S : Finset D) :
    points (S.map p.toEmbedding) = mapTests p (points S) := by
  ext T
  simp [points,mapTests]
  exact ⟨fun ⟨y,h,e⟩ => ⟨p.symm y,h,by simpa using e⟩,
    fun ⟨x,h,e⟩ => ⟨p x,by simpa using h,e⟩⟩

namespace Bank
variable (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
  {A : Bank G a} {B : Bank H b} {U S : Finset D}

variable {f : Finset D → ℕ} {m : Families D} {x : D} {k : ℕ}

theorem repair_hit (h : x ∈ S) (t : ℕ) : x ∈ repair f k m x t S := by
  induction t generalizing S with
  | zero => exact h
  | succ t ih =>
    rw [repair]
    split
    · exact ih (mem_filter.mpr ⟨h,fun _ _ => Iff.rfl⟩)
    · exact h

theorem point_leaf {L : List (Finset D)} (h : x ∈ S) (test : {x} ∈ L) :
    sweep f k m x L S = {x} := by
  induction L generalizing S with
  | nil => simp at test
  | cons T L ih =>
    let P := side S T x
    have self : x ∈ P := (side_spec ..).mpr ⟨h,Iff.rfl⟩
    rw [sweep]
    rcases List.mem_cons.mp test with rfl | inL
    · have eq : side S {x} x = {x} := by ext y; simp [side_spec]; grind
      have fixRepair (t : ℕ) : repair f k m x t {x} = {x} :=
        Subset.antisymm (repair_part ..) (singleton_subset_iff.mpr (repair_hit (mem_singleton_self _) t))
      have fixSweep (P : List (Finset D)) : sweep f k m x P {x} = {x} := by
        induction P with
        | nil => rfl
        | cons R P u =>
          have same : side {x} R x = {x} := by ext z; simp [side_spec]; grind
          simp only [sweep,same,fixRepair,u]
      simp only [eq,fixRepair,fixSweep]
    · exact ih (repair_hit self _) inL

def small (k : ℕ) (A : Bank G a) : Bank G a :=
  fun S => swept enc k (Listings.all (points S)) A S

theorem small_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (ok : ∀ x ∈ S, At e p A B {x}) : At e p (small enc k A) (small enc k B) S := by
  have move : (Listings.all (points (S.map p.toEmbedding))).orders =
      (Listings.all (points S)).orders.image (reindex p) := by
    rw [points_map]
    exact allOrders_map p _
  apply swept_map enc iso atoms _ _ move
  intro x h
  have eq : subdivision G a S k (Listings.all (points S)).orders x = {x} := by
    have leaf (L) (m : L ∈ (Listings.all (points S)).orders) :
        sweep (cutRank G.edge ∘ expand a) (3*k) (markerFamily G.edge a) x L S = {x} := by
      apply point_leaf h
      rw [← List.mem_toFinset,(Listings.all (points S)).full L m]
      exact mem_image_of_mem (fun i => ({i} : Finset D)) h
    obtain ⟨L,u⟩ := (Listings.all (points S)).live
    ext y
    simp only [subdivision,partition,block,mem_filter,id_eq]
    exact ⟨fun z => leaf L u ▸ z.2 L u, fun m =>
      ⟨(mem_singleton.mp m).symm ▸ h,fun P hp => by rw [leaf P hp]; exact m⟩⟩
  rw [eq]
  exact ok x h

end Bank
end Rankwidth
end
