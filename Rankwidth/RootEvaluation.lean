module

public import Rankwidth.Width

/-! A full evaluation on original vertices. A single prediction rule at each positive width suffices for all graphs and all their marked copies. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

abbrev RootEntry (G : Graph V C) := PieceTable G (expand id univ)

def Computed (F : FarRule V k) (enc : C ↪ ℕ) (G : Graph V C) (A : RootEntry G) : Prop :=
  2 ≤ Fintype.card V → Evaluation F enc G (start G) univ A

theorem computed_exists (F : FarRule V k) (enc : C ↪ ℕ) (G : Graph V C)
    (pos : 0 < k) (t : Tree (cutRank G.edge) k univ) : ∃ A, Computed F enc G A := by
  by_cases large : 2 ≤ Fintype.card V
  · have far : FarLemma G.edge id k := by
      intro L ne low
      obtain ⟨pred,_⟩ := F.onAtoms_sound G.sym L ne low
      exact ⟨pred⟩
    obtain ⟨_,sch,_⟩ := root_schedule G t pos large far
    obtain ⟨A,run⟩ := sch.eval F enc (start G)
    exact ⟨A,fun _ => run⟩
  exact ⟨start G univ,fun m => False.elim (large m)⟩

theorem computed_map (iso : Iso G H e) {F : FarRule V k} {enc : C ↪ ℕ}
    (pos : 0 < k) (t : Tree (cutRank G.edge) k univ)
    {A : RootEntry G} {B : RootEntry H} (l : Computed F enc G A) (r : Computed F enc H B) :
    Aligned e A B := by
  by_cases large : 2 ≤ Fintype.card V
  · exact (l large).respects iso t pos e (fun _ => rfl) (map_univ_of_surjective e.surjective)
      (fun x _ => thin_map iso _ (by simp) _ _) (r large)
  apply Aligned.thin iso _ _ A B _ rfl
  · simp [expand_id]
  · simp [expand_id]; omega
  · have eq : (univ : Finset V).map e.toEmbedding = univ := map_univ_of_surjective e.surjective
    simpa only [expand_id,eq] using (iso.rank univ).symm

theorem root_rank (G : Graph V C) : cutRank G.edge univ = 0 := by
  rw [← cutRank_symm G.edge univ G.sym]
  apply Nat.eq_zero_of_le_zero
  apply (rectangle G.edge _ _).rank_le_card_height.trans
  simp

def Table.resize {S : Finset V} {q r n m : ℕ} (rank : q = r) (size : n = m)
    (A : Table G S q n) : Table G S r m := size ▸ rank ▸ A

theorem Aligned.resize {S T : Finset V} {q q' n n' r m : ℕ} {A : Table G S q n} {B : Table H T q' n'}
    (h : Aligned e A B) (a : q = r) (b : n = m) (c : q' = r) (d : n' = m) :
    Matches e (A.resize a b) (B.resize c d) := by
  subst q n q' n'
  exact h.matches

def RootEntry.finish (A : RootEntry G) : Table G univ 0 (Fintype.card V) :=
  (PieceTable.castSet (expand_id univ) A).resize (root_rank G) card_univ

variable (rules : ∀ i, FarRule V i) (enc : C ↪ ℕ)

def rootRun (G : Graph V C) : RootEntry G :=
  (computed_exists (rules (width G)) enc G (width_spec G).1 (width_spec G).2).choose

theorem rootRun_spec (G : Graph V C) :
    Computed (rules (width G)) enc G (rootRun rules enc G) :=
  (computed_exists (rules (width G)) enc G (width_spec G).1 (width_spec G).2).choose_spec

def hierarchy : RootTables V C where
  build G := RootEntry.finish (rootRun rules enc G)
  natural := by
    intro G H e iso
    have right := rootRun_spec rules enc H
    rw [← iso.width_eq] at right
    have ok := computed_map iso (width_spec G).1 (width_spec G).2 (rootRun_spec rules enc G) right
    exact (Aligned.castSet (expand_id univ) (expand_id univ) ok).resize _ _ _ _

end Rankwidth
end
