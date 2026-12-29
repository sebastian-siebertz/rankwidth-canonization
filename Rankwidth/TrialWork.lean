module

public import Rankwidth.Preparation
public import Rankwidth.PieceWork

/-! Reserve one partition pass, basis and word tests, a listing allowance, and the table circuit with up to one marker batch per elementary stage of its sweep budget. Three joins and a minimum comparison suffice after the distinct pieces are available. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace High
variable {n b : ℕ}

open Trial Bank

def block (k n b : ℕ) := ((1+b)+b^5) + localSteps k n * (1+b)

theorem block_bound (s : Fits k n b) : block k n b ≤ b^7 := by
  have two : 1+b ≤ b^2 := by nlinarith [s.four]
  have v := Fits.times (s.line s.tables (i := 1)) two
  exact s.plus (s.plus (s.up two (by decide)) le_rfl) (s.up v (by decide))

variable (F : FarRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {w : D → ℕ} {v : Data D V}
  (enc : C ↪ ℕ) (A : Bank G a)

def Attempt (b : ℕ) (X : Finset D) (w : D → ℕ) (v : Data D V)
    (out : PieceTable G (expand a X)) (r : ℕ) :=
  ∃ (B : Bank G a) (n : Finset D → ℕ),
    (∀ S ∈ jobs F G a w X v, Piece enc k b A S (B S) (n S)) ∧
    out = withTables F enc A (cache A B (jobs F G a w X v)) w v X ∧
    r = 4 + ∑ S ∈ jobs F G a w X v, n S * block k (Fintype.card V) b

theorem attempt (s : Fits k (Fintype.card V) b) (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (pos : 0 < k) (ok : Valid F T t X w v) :
    ∃ r, Attempt F enc A b X w v (run F enc w A v X) r ∧ r ≤ b^12 := by
  classical
  have size := (card_le_univ X).trans (Fintype.card_le_of_surjective a I.onto)
  let L := jobs F G a w X v
  have each (S) (m : S ∈ L) :
      ∃ n, Piece enc k b A S (piece enc k A S) n ∧ n ≤ 2*Fintype.card V+1 := by
    obtain ⟨inc,ready⟩ := job_ready F ok m
    obtain ⟨n,h,b⟩ := piece_run s enc tree I.onto (I.moves (cutRank_connectivity G.edge G.sym))
      I.low pos (fun x u => I.active x (inc u)) ready A
    have := card_le_card inc
    exact ⟨n,h,by omega⟩
  choose! n data using each
  refine ⟨4 + ∑ S ∈ L, n S * block k (Fintype.card V) b,⟨piece enc k A,n,fun S m => (data S m).1,?_,rfl⟩,?_⟩
  · exact (use_jobs F enc A _ (fun S m => by simp only [cache,ite_eq_left m])).symm
  have sz := s.size
  have four := s.four
  have cnt : L.card ≤ b^2 := (job_count ..).trans (by nlinarith)
  have bound (S) (m : S ∈ L) : n S * block k (Fintype.card V) b ≤ b^9 :=
    Fits.times ((data S m).2.trans (show 2*Fintype.card V+1 ≤ b^2 by nlinarith)) (block_bound s)
  apply s.plus (s.line four (by decide))
  apply (sum_le_sum bound).trans
  rw [sum_const,smul_eq_mul]
  exact Fits.times cnt le_rfl

end High

end Rankwidth
end
