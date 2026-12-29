module

public import Rankwidth.Graphs

/-! Section 9. A greedy search with an extension test and a stabilizer chain.
The search never enumerates the permutations of the input. -/
@[expose] public section
namespace Rankwidth
open Finset Equiv
variable {V C : Type} [DecidableEq V]

abbrev Test (V : Type) := Finset V → Perm V → Bool

def Extends (R : Perm V → Prop) (S : Finset V) (p : Perm V) :=
  ∃ d, R d ∧ ∀ x ∈ S, d x = p x

def Correct (R : Perm V → Prop) (t : Test V) :=
  ∀ S p, t S p = true ↔ Extends R S p

noncomputable def isoTest [Fintype V] (F : Canonizer V (C × Option V))
    (G H : Graph V C) : Test V := by
  classical
  exact fun S p => decide
    (F.run (mark G (tags S)) = F.run (mark H (fun x => tags S (p.symm x))))

theorem isoTest_correct [Fintype V] (F : Canonizer V (C × Option V))
    (G H : Graph V C) : Correct (Iso G H) (isoTest F G H) := by
  intro S p
  simp only [isoTest, decide_eq_true_eq]
  exact extension_test F G H S p

def move (p : Perm V) (x y : V) := p.trans (swap (p x) y)

def candidate (t : Test V) (S : Finset V) (p : Perm V) (x y : V) : Bool :=
  decide (∀ z ∈ S, move p x y z = p z) && t (insert x S) (move p x y)

/-- The correct next image can be obtained by a single transposition
without changing any image already prescribed. -/
theorem move_preserves {d p : Perm V} {S : Finset V} (h : ∀ z ∈ S, d z = p z) (x : V) :
    ∀ z ∈ S, move p x (d x) z = p z := by
  intro z hz
  by_cases a : z = x
  · subst z; simp [move,h x hz]
  · have b : p z ≠ d x := by rw [← h z hz]; exact d.injective.ne a
    exact swap_apply_of_ne_of_ne (p.injective.ne a) b

/-- Try images in the supplied order, then continue with the next vertex. -/
def search (t : Test V) (all : List V) : List V → Finset V → Perm V → Perm V
  | [], _, p => p
  | x :: xs, S, p =>
    match all.find? (candidate t S p x) with
    | none => p
    | some y => search t all xs (insert x S) (move p x y)

theorem search_correct {R : Perm V → Prop} {t : Test V} (ok : Correct R t)
    {all : List V} (covers : ∀ x, x ∈ all) (xs : List V) (S : Finset V) (p : Perm V)
    (possible : Extends R S p) (todo : ∀ x, x ∈ S ∨ x ∈ xs) :
    R (search t all xs S p) ∧ ∀ z ∈ S, search t all xs S p z = p z := by
  induction xs generalizing S p with
  | nil =>
    obtain ⟨d,hd,h⟩ := possible
    have e : d = p := Perm.ext (fun x => h x (by simpa using todo x))
    exact ⟨e ▸ hd,fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [search]
    cases q : all.find? (candidate t S p x) with
    | none =>
      obtain ⟨d,hd,h⟩ := possible
      have m := move_preserves h x
      exfalso
      apply List.find?_eq_none.mp q (d x) (covers _)
      simp only [candidate, Bool.and_eq_true, decide_eq_true_eq, ok _ _]
      refine ⟨m,d,hd,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [move]
      · rw [m z hz,h z hz]
    | some y =>
      have good := List.find?_some q
      simp only [candidate, Bool.and_eq_true, decide_eq_true_eq, ok _ _] at good
      have rest : ∀ z, z ∈ insert x S ∨ z ∈ xs := by
        intro z; specialize todo z
        simp only [mem_insert,List.mem_cons] at *
        tauto
      obtain ⟨a,b⟩ := ih (insert x S) _ good.2 rest
      exact ⟨a,fun z hz => (b z (mem_insert_of_mem hz)).trans (good.1 z hz)⟩

variable {n : ℕ}

def vertices (n : ℕ) : List (Fin n) := List.finRange n

theorem covers (v : Fin n) : v ∈ vertices n := by simp [vertices]

def witness (t : Test (Fin n)) (S : Finset (Fin n)) (p : Perm (Fin n)) :=
  search t (vertices n) (vertices n) S p

theorem witness_correct {R : Perm (Fin n) → Prop} {t} (ok : Correct R t)
    {S p} (h : Extends R S p) : R (witness t S p) ∧ ∀ z ∈ S, witness t S p z = p z :=
  search_correct ok covers _ _ _ h (fun _ => Or.inr (covers _))

def first (i : Fin n) : Finset (Fin n) := univ.filter (· ≤ i)

def representative (t : Test (Fin n)) (i y : Fin n) : Perm (Fin n) :=
  if i ≤ y ∧ t (first i) (swap i y) = true then
    witness t (first i) (swap i y)
  else 1

def generators (t : Test (Fin n)) : Finset (Perm (Fin n)) :=
  univ.image fun z : Fin n × Fin n => representative t z.1 z.2

theorem generators_card (t : Test (Fin n)) : (generators t).card ≤ n*n := by
  apply card_image_le.trans
  simp [Fintype.card_prod]

theorem generators_correct (A : Subgroup (Perm (Fin n))) {t}
    (ok : Correct (· ∈ A) t) : Subgroup.closure (generators t : Set (Perm (Fin n))) = A := by
  let B := Subgroup.closure (generators t : Set (Perm (Fin n)))
  apply le_antisymm
  · apply (Subgroup.closure_le A).mpr
    intro g hg
    obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp hg
    unfold representative
    split
    · next q => exact (witness_correct ok ((ok _ _).mp q.2)).1
    · exact A.one_mem
  · have chain (r : ℕ) : ∀ g ∈ A, (∀ j : Fin n, j.val + r < n → g j = j) → g ∈ B := by
      induction r with
      | zero =>
        intro g _ fix
        have h : g = 1 := Perm.ext fun j => fix j (by omega)
        rw [h]; exact B.one_mem
      | succ r ih =>
        intro g hg fix
        by_cases hr : n ≤ r
        · exact ih g hg (fun _ h => by omega)
        let i : Fin n := ⟨n - r - 1,by omega⟩
        have fi : ∀ j, j < i → g j = j := by
          intro j hj
          exact fix j (by change j.val < n - r - 1 at hj; omega)
        have inc : i ≤ g i := by
          by_contra! h
          exact (ne_of_lt h) (g.injective (fi _ h))
        have prescribed : ∀ z ∈ first i, g z = swap i (g i) z := by
          intro z hz
          have le := (mem_filter.mp hz).2
          rcases le.eq_or_lt with rfl | less
          · simp
          · rw [fi _ less, swap_apply_of_ne_of_ne (ne_of_lt less)
              (ne_of_lt (lt_of_lt_of_le less inc))]
        have yes := (ok _ _).mpr ⟨g,hg,prescribed⟩
        let a := representative t i (g i)
        have ha : a ∈ B := Subgroup.subset_closure (mem_image.mpr
          ⟨(i,g i),mem_univ _,rfl⟩)
        have aq : a ∈ A ∧ ∀ z ∈ first i, a z = swap i (g i) z := by
          dsimp [a,representative]
          rw [ite_eq_left ⟨inc,yes⟩]
          exact witness_correct ok ((ok _ _).mp yes)
        have rest : a⁻¹ * g ∈ B := by
          apply ih _ (A.mul_mem (A.inv_mem aq.1) hg)
          intro j hj
          have mem : j ∈ first i := mem_filter.mpr ⟨mem_univ _,by change j.val ≤ n - r - 1; omega⟩
          change a.symm (g j) = j
          rw [prescribed j mem, ← aq.2 j mem, Equiv.symm_apply_apply]
        simpa using B.mul_mem ha rest
    intro g hg
    exact chain n g hg (fun _ h => by omega)

/-- Recovery of the full labeling coset for a given numbered copy. Only
the marked-graph canonizer is called inside the two searches. -/
theorem full_labelings (F : Canonizer (Fin n) (C × Option (Fin n)))
    (G H : Graph (Fin n) C) (copy : ∃ e, Iso G H e) :
    let π := witness (isoTest F G H) ∅ 1
    let T := generators (isoTest F G G)
    Iso G H π ∧ T.card ≤ n*n ∧ Subgroup.closure (T : Set (Perm (Fin n))) = Aut G ∧
      ∀ d, Iso G H d ↔ ∃ a ∈ Subgroup.closure (T : Set (Perm (Fin n))), a.trans π = d := by
  obtain ⟨e,he⟩ := copy
  have pi : Iso G H (witness (isoTest F G H) ∅ 1) :=
    (witness_correct (isoTest_correct F G H) ⟨e,he,by simp⟩).1
  have group := generators_correct (Aut G) (isoTest_correct F G G)
  refine ⟨pi, generators_card _, group, ?_⟩
  rw [group]
  exact coset pi

end Rankwidth
