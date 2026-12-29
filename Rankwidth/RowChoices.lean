module

public import Rankwidth.Trials

/-! Generate small sets from a bounded pool by using padded tuples. In a correction matrix one representative per distinct row suffices. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Metric
variable {M P : Matrix V V Bit} {w : D → ℕ} {S : Finset V}

def unpack (U : Finset V) (m : ℕ) (f : Fin m → Option ↥U) : Finset V :=
  univ.biUnion fun i => match f i with
    | none => ∅
    | some x => {x.val}

def subsets (U : Finset V) (m : ℕ) := univ.image (unpack U m)

omit [Fintype V] in
theorem subsets_bound (U : Finset V) (m : ℕ) :
    (subsets U m).card ≤ (U.card + 1)^m := by
  apply card_image_le.trans
  simp

omit [Fintype V] in
theorem subset_mem {U : Finset V} (inc : S ⊆ U) {m : ℕ} (bd : S.card ≤ m) :
    S ∈ subsets U m := by
  let f (i : Fin m) : Option ↥U :=
    if h : i.val < S.card then
      let x := S.equivFin.symm ⟨i.val,h⟩
      some ⟨x.val,inc x.property⟩ else none
  refine mem_image.mpr ⟨f,mem_univ _,?_⟩
  ext x
  rw [unpack,mem_biUnion]
  constructor
  · rintro ⟨i,_,h⟩
    by_cases v : i.val < S.card
    · simp [f,v] at h
      rw [h]
      exact Subtype.property _
    · simp [f,v] at h
  · intro h
    let i := S.equivFin ⟨x,h⟩
    refine ⟨Fin.castLE bd i,mem_univ _,?_⟩
    simp [f,i]

def different (P : Matrix V V Bit) := univ.image (fun i => P i)

def representative (P : Matrix V V Bit) (r : ↥(different P)) : V :=
  (mem_image.mp r.property).choose

def reps (P : Matrix V V Bit) : Finset V := univ.image (representative P)

def reduceRow (P : Matrix V V Bit) (i : V) : V :=
  representative P ⟨P i,mem_image_of_mem (fun j => P j) (mem_univ i)⟩

omit [DecidableEq V] in
theorem reduced (P : Matrix V V Bit) (i : V) : P (reduceRow P i) = P i :=
  (mem_image.mp (show P i ∈ different P from mem_image_of_mem (fun j => P j) (mem_univ i))).choose_spec.2

theorem rows_reduced (P : Matrix V V Bit) (S : Finset V) :
    rowsOn P (S.image (reduceRow P)) univ = rowsOn P S univ := by
  unfold rowsOn
  congr 1
  ext x
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    exact ⟨y,m,funext fun j => congrFun (reduced P y).symm j.val⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨reduceRow P i,mem_image_of_mem _ h,funext fun j => congrFun (reduced P i) j.val⟩

theorem shade_reduced (M P : Matrix V V Bit) (a : V → D) (S : Finset V) :
    shade M P a (S.image (reduceRow P)) = shade M P a S := by
  classical
  unfold shade selected
  apply congrArg (paint _)
  apply filter_congr
  intro t _
  rw [rows_reduced]

end Metric

end Rankwidth
end
