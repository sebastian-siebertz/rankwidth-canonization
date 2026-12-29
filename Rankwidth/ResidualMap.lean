module

public import Rankwidth.SampleMap

/-! The row span, the partition into residual components and the
designation of the remainder are all independent of the labels. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Weight
variable {V D E : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {M N P Q : Matrix V V Bit}
  {e : V ≃ V} {p : D ≃ E} {X : Finset D} {k : ℕ}

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem chain_map (edge : ∀ i j, Q (e i) (e j) = P i j) (atoms : ∀ i, b (e i) = p (a i))
    {x y : D} (h : Relation.ReflTransGen (Link a P) x y) :
    Relation.ReflTransGen (Link b Q) (p x) (p y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,j,rfl,rfl,ne⟩ := step
    exact .tail ih ⟨e i,e j,atoms _,atoms _,by rwa [edge]⟩

omit [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq E] in
theorem components_map (edge : ∀ i j, Q (e i) (e j) = P i j) (atoms : ∀ i, b (e i) = p (a i))
    (x : D) : components b Q (p x) = p.finsetCongr (components a P x) := by
  classical
  ext y
  obtain ⟨z,rfl⟩ := p.surjective y
  simp only [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply,
    components,mem_filter,mem_univ,true_and]
  refine ⟨fun h => ?_,chain_map edge atoms⟩
  have inv (i j) : P (e.symm i) (e.symm j) = Q i j := by simpa using (edge (e.symm i) (e.symm j)).symm
  have back (i) : a (e.symm i) = p.symm (b i) := by
    apply p.injective
    rw [← atoms,e.apply_symm_apply,p.apply_symm_apply]
  simpa using chain_map inv back h

theorem span_iff (P : Matrix V V Bit) (S T : Finset V) :
    rowsOn P S univ ≤ rowsOn P T univ ↔
      (rectangle P (S ∪ T) univ).rank = (rectangle P T univ).rank := by
  rw [← rows_dim,← rows_dim,rows_union]
  constructor
  · intro l
    rw [sup_eq_right.mpr l]
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_eq le_sup_right h.symm).symm

theorem span_map (edge : ∀ i j, Q (e i) (e j) = P i j) (S T : Finset V) :
    rowsOn Q (S.map e.toEmbedding) univ ≤ rowsOn Q (T.map e.toEmbedding) univ ↔
      rowsOn P S univ ≤ rowsOn P T univ := by
  have eq (U : Finset V) : (rectangle Q (U.map e.toEmbedding) univ).rank = (rectangle P U univ).rank := by
    have eq : univ.map e.toEmbedding = univ := map_univ_of_surjective e.surjective
    have z := rect_transport e edge U univ
    rw [eq] at z
    exact z
  rw [span_iff,span_iff,← map_union,eq,eq]

def shade (M P : Matrix V V Bit) (a : V → D) (B : Finset V) :=
  let c := components a (M+P)
  paint c (selected P a c B)

theorem shade_map (edge : ∀ i j, N (e i) (e j) = M i j) (atoms : ∀ i, b (e i) = p (a i))
    (agree : ∀ i j, Q (e i) (e j) = P i j) (B : Finset V) (x : D) :
    shade N Q b (B.map e.toEmbedding) (p x) = p.finsetCongr.optionCongr (shade M P a B x) := by
  classical
  let c := components a (M+P)
  let d := components b (N+Q)
  have change (y) : d (p y) = p.finsetCongr (c y) :=
    components_map (e := e) (Q := N+Q) (P := M+P) (by intro i j; simp [edge,agree]) atoms y
  have eq : expand b (expand d {d (p x)}) = (expand a (expand c {c x})).map e.toEmbedding := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    simp only [mem_expand,mem_map_equiv,Equiv.symm_apply_apply,atoms,change,mem_singleton,
      Equiv.apply_eq_iff_eq]
  have sel : d (p x) ∈ selected Q b d (B.map e.toEmbedding) ↔ c x ∈ selected P a c B := by
    simp only [selected,mem_filter,mem_univ,true_and,eq,span_map agree]
  change paint d (selected Q b d (B.map e.toEmbedding)) (p x) =
    p.finsetCongr.optionCongr (paint c (selected P a c B) x)
  by_cases m : c x ∈ selected P a c B
  · rw [paint,paint,ite_eq_left (sel.mpr m),ite_eq_left m,change]
    rfl
  · rw [paint,paint,ite_eq_right (mt sel.mp m),ite_eq_right m]
    rfl

end Rankwidth.Metric
end
