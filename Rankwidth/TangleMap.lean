module

public import Rankwidth.TerminalRun

/-! Isomorphisms preserve the first order of disagreement and all
minimal distinguishing sides. If there is no disagreement, the
terminal height and orientation are forced. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {f : Finset D → ℕ} {g : Finset E → ℕ} {j k n : ℕ} (p : D ≃ E)
  (rank : ∀ S, g (S.map p.toEmbedding) = f S)

def Tangle.pull (rank : ∀ S, g (S.map p.toEmbedding) = f S) (t : Tangle g j) : Tangle f j where
  small S := t.small (S.map p.toEmbedding)
  low S m := by rw [← rank]; exact t.low _ m
  orient S le := by rw [← map_complement]; exact t.orient _ ((rank S).le.trans le)
  single x le := by
    rw [← rank,map_singleton] at le
    rw [map_singleton]
    exact t.single _ le
  three X Y Z a b c cover := by
    apply t.three _ _ _ a b c
    rw [← map_union,← map_union,cover]
    exact map_univ_of_surjective p.surjective

include rank

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
theorem reverse_rank (S : Finset E) : f (S.map p.symm.toEmbedding) = g S := by
  rw [← rank,map_back]

theorem distinguishes_map (j : ℕ) (S : Finset D) :
    Distinguishes g j (S.map p.toEmbedding) ↔ Distinguishes f j S := by
  constructor
  · rintro ⟨⟨t,a⟩,s,b⟩
    exact ⟨⟨t.pull p rank,a⟩,s.pull p rank,b⟩
  · rintro ⟨⟨t,a⟩,s,b⟩
    have eq : (S.map p.toEmbedding).map p.symm.toEmbedding = S := map_back p.symm _
    exact ⟨⟨t.pull p.symm (reverse_rank p rank),show t.small _ by rwa [eq]⟩,
      s.pull p.symm (reverse_rank p rank),show ¬s.small _ by rwa [eq]⟩

theorem chosen_map (j : ℕ) (S : Finset D) :
    Chosen g j (S.map p.toEmbedding) ↔ Chosen f j S := by
  constructor
  · intro h
    refine ⟨(distinguishes_map p rank j _).mp h.diff,?_⟩
    intro Z m n
    exact h.minimal _ (map_ssubset_map.mpr m) ((distinguishes_map p rank _ _).mpr n)
  · intro h
    refine ⟨(distinguishes_map p rank j _).mpr h.diff,?_⟩
    intro Z m n
    rw [← map_back p Z] at m n
    exact h.minimal _ (map_ssubset_map.mp m) ((distinguishes_map p rank _ _).mp n)

theorem Terminal.height_le (h : Connectivity g) (T : Terminal f k j) (R : Terminal g k n)
    (bound : n ≤ k+1) : n ≤ j := by
  by_contra! less
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨t,_⟩ := R.realized i rfl
  exact T.maximal (by omega) ((t.truncate h j (by omega)).pull p rank)

theorem Terminal.orientation (T : Terminal f k j) (R : Terminal g k j) (S : Finset D) :
    R.small (S.map p.toEmbedding) ↔ T.small S := by
  cases j with
  | zero =>
    exact iff_of_false (fun m => Nat.not_lt_zero _ (R.low _ m)) (fun m => Nat.not_lt_zero _ (T.low _ m))
  | succ i =>
    obtain ⟨t,eq⟩ := R.realized i rfl
    by_cases low : f S ≤ i
    · rw [eq]
      exact (T.unique i (by omega) (t.pull p rank) S low).symm
    · exact iff_of_false (fun m => low ((rank S).ge.trans (Nat.le_of_lt_succ (R.low _ m))))
        (fun m => low (Nat.le_of_lt_succ (T.low _ m)))

end Rankwidth
end
