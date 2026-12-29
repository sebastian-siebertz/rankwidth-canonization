module

public import Rankwidth.FlatOrders
public import Rankwidth.FairCuts

/-! The two sources of test orders. The large family uses the
port bases. Only the family of at most six sets uses permutations. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D E V W C : Type} [DecidableEq D] [DecidableEq E]
  {F : Finset (Finset D)}

def allOrders (F : Finset (Finset D)) := F.toList.permutations.toFinset

theorem mem_allOrders {L : List (Finset D)} :
    L ∈ allOrders F ↔ L.Nodup ∧ L.toFinset = F := by
  rw [allOrders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr (nodup_toList _),by ext; simp [h.mem_iff]⟩
  · rintro ⟨distinct,rfl⟩
    exact (List.perm_ext_iff_of_nodup distinct (nodup_toList _)).mpr (by simp)

theorem allOrders_bound (few : F.card ≤ 6) : (allOrders F).card ≤ 720 := by
  apply (List.toFinset_card_le _).trans
  rw [List.length_permutations,length_toList]
  exact (Nat.factorial_le few).trans (by decide)

theorem allOrders_map (p : D ≃ E) (F : Finset (Finset D)) :
    allOrders (mapTests p F) = (allOrders F).image (fun L => L.map (fun S => S.map p.toEmbedding)) := by
  have forward {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ≃ B)
      (K : Finset (Finset A)) (L : List (Finset A)) (m : L ∈ allOrders K) :
      L.map (fun S => S.map e.toEmbedding) ∈ allOrders (mapTests e K) := by
    obtain ⟨distinct,eq⟩ := mem_allOrders.mp m
    apply mem_allOrders.mpr
    exact ⟨distinct.map (fun _ _ h => map_injective _ h),by rw [List.toFinset_map,eq]; rfl⟩
  ext L
  constructor
  · intro m
    have rev := forward p.symm _ L m
    have back : mapTests p.symm (mapTests p F) = F := by
      unfold mapTests
      rw [image_image]
      have eq : (fun x : Finset D => (x.map p.toEmbedding).map p.symm.toEmbedding) = id :=
        funext (fun x => map_back p.symm x)
      simp only [Function.comp_def,eq,image_id]
    rw [back] at rev
    exact mem_image.mpr ⟨_,rev,by simp [List.map_map,Function.comp_def,map_back]⟩
  · intro m
    obtain ⟨K,k,rfl⟩ := mem_image.mp m
    exact forward p F K k

variable [Fintype V] [DecidableEq V] [Fintype D]
  [Fintype W] [DecidableEq W] [Fintype E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {X : Finset D} {e : V ≃ W} {p : D ≃ E}

def subdivision (G : Graph V C) (a : V → D) (X : Finset D)
    (k : ℕ) (O : Finset (List (Finset D))) :=
  partition (cutRank G.edge ∘ expand a) (3*k) (markerFamily G.edge a) X id O

omit [Fintype D] [Fintype E] in
theorem subdivision_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i))
    (X : Finset D) (k : ℕ) (O : Finset (List (Finset D))) (x : D) :
    subdivision H b (X.map p.toEmbedding) k
      (O.image (fun L => L.map (fun S => S.map p.toEmbedding))) (p x) =
    (subdivision G a X k O x).map p.toEmbedding := by
  have rank := atom_rank e p iso.edge atms
  have natural := marker_transport e p iso.edge atms
  have sw := sweep_map (b := 3*k) (f := cutRank G.edge ∘ expand a)
    (g := cutRank H.edge ∘ expand b) (m := markerFamily G.edge a)
    (n := markerFamily H.edge b) p rank natural
  ext y
  obtain ⟨z,rfl⟩ := p.surjective y
  simp only [subdivision,partition,block,mem_map_equiv,Equiv.symm_apply_apply,mem_filter,
    forall_mem_image,id_eq,sw]

end Rankwidth
end
