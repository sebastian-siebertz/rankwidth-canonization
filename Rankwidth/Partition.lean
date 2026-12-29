module

public import Rankwidth.Sweep
public import Rankwidth.Division

/-! The common partition constructed by the algorithm and its behaviour
under arbitrary permutations of the atoms and the orders of the tests. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V W I J : Type} [DecidableEq V] [DecidableEq W]
  [DecidableEq I] [DecidableEq J] {X : Finset V}
  {f : Finset V → ℕ} {g : Finset W → ℕ} {b : ℕ} {m : Families V} {n : Families W}

def partition (f : Finset V → ℕ) (b : ℕ) (m : Families V)
    (X : Finset V) (order : I → List (Finset V)) (orders : Finset I) (x : V) :=
  block X (fun i y => sweep f b m y (order i) X) orders x

theorem partition_valid {F : Finset (Finset V)} {r q : ℕ} (tests : Tests f X F r q)
    (ok : Repairs f b X m) (low : f X ≤ b) {orders : Finset I} (ne : orders.Nonempty)
    {order : I → List (Finset V)} (all : ∀ i ∈ orders, (order i).toFinset = F)
    (x : V) (hx : x ∈ X) :
    let part := partition f b m X order orders
    x ∈ part x ∧ part x ⊂ X ∧ Settled F (part x) ∧ f (part x) ≤ b ∧
      ∀ y ∈ part x, part y = part x := by
  let L := fun i y => sweep f b m y (order i) X
  have leaves (i) (hi : i ∈ orders) (y) (hy : y ∈ X) :
      y ∈ L i y ∧ L i y ⊆ X ∧ Path f F X (L i y) ∧ Settled F (L i y) ∧
      f (L i y) ≤ b ∧ ∀ z ∈ L i y, L i z = L i y := by
    have a := sweep_leaf (F := F) ok (order i) (Subset.refl _) low hy
      (fun T t => by rw [← all i hi]; exact List.mem_toFinset.mpr t)
    rw [all i hi] at a
    exact a
  obtain ⟨self,settled,small,same⟩ := common_refinement leaves ne x hx
  refine ⟨self,⟨filter_subset _ _,?_⟩,settled,small,same⟩
  intro sub
  obtain ⟨T,t⟩ := tests.many
  obtain ⟨⟨y,hy⟩,st,_⟩ := tests.proper T t
  rcases settled T t with l | r
  · exact st.2 (sub.trans l)
  · exact disjoint_left.mp r (sub (st.1 hy)) hy

def mapTests (e : V ≃ W) (U : Finset (Finset V)) := U.image (fun T => T.map e.toEmbedding)

theorem side_map (e : V ≃ W) (S T : Finset V) (x : V) :
    side (S.map e.toEmbedding) (T.map e.toEmbedding) (e x) = (side S T x).map e.toEmbedding := by
  ext w
  simp only [side_spec,mem_map_equiv,Equiv.symm_apply_apply]

theorem cell_map (e : V ≃ W) (S : Finset V) (U : Finset (Finset V)) (x : V) :
    cell (S.map e.toEmbedding) (mapTests e U) (e x) = (cell S U x).map e.toEmbedding := by
  ext w
  simp only [cell,mapTests,mem_filter,mem_map_equiv,Equiv.symm_apply_apply,forall_mem_image]

variable (e : V ≃ W) (rank : ∀ S, g (S.map e.toEmbedding) = f S)
  (natural : ∀ S, n (S.map e.toEmbedding) = mapTests e (m S))
include rank natural

theorem repair_map (x : V) (t : ℕ) (S : Finset V) :
    repair g b n (e x) t (S.map e.toEmbedding) = (repair f b m x t S).map e.toEmbedding := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [repair,repair,rank,natural,cell_map]
    split
    · exact ih _
    · rfl

theorem sweep_map (x : V) (L : List (Finset V)) (S : Finset V) :
    sweep g b n (e x) (L.map (fun T => T.map e.toEmbedding)) (S.map e.toEmbedding) =
      (sweep f b m x L S).map e.toEmbedding := by
  induction L generalizing S with
  | nil => rfl
  | cons T L ih =>
    simp only [List.map_cons,sweep,side_map,rank,repair_map e rank natural,ih]

omit [DecidableEq I] in
theorem partition_map (p : I ≃ J) (orders : Finset I) (order : I → List (Finset V))
    (other : J → List (Finset W))
    (compat : ∀ i ∈ orders, other (p i) = (order i).map (fun T => T.map e.toEmbedding))
    (x : V) :
    partition g b n (X.map e.toEmbedding) other (orders.map p.toEmbedding) (e x) =
      (partition f b m X order orders x).map e.toEmbedding := by
  apply block_transport e p x
  intro i hi
  rw [compat i hi,sweep_map e rank natural]

end Rankwidth
