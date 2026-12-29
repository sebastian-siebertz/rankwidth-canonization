module

public import Rankwidth.TrialJobs
public import Rankwidth.Detailed

/-! Charge one unit per trial and one unit per node of each shared suitable-set computation. All the trial outputs are the original ones. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Trial
open Bank
variable (F : FarRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {w : D → ℕ} {v : Data D V}

def perTrial (n : ℕ) := 1 + (n+4)*(2*n+1)
def trials (k n : ℕ) := 2^(30785*k^2)*(n+1)^2
def allowance (k n : ℕ) := 1 + trials k n * perTrial n

variable (enc : C ↪ ℕ) (A : Bank G a)

def JobRun (X : Finset D) (w : D → ℕ) (v : Data D V)
    (out : PieceTable G (expand a X)) (r : ℕ) :=
  ∃ (B : Bank G a) (n : Finset D → ℕ),
    (∀ S ∈ jobs F G a w X v, Detailed enc k A S (B S) (n S)) ∧
    out = withTables F enc A (cache A B (jobs F G a w X v)) w v X ∧
    r = 1 + ∑ S ∈ jobs F G a w X v, n S

theorem job_run (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (pos : 0 < k) (ok : Valid F T t X w v) :
    ∃ r, JobRun F enc A X w v (run F enc w A v X) r ∧ r ≤ perTrial (Fintype.card V) := by
  classical
  have size := (card_le_univ X).trans (Fintype.card_le_of_surjective a I.onto)
  let L := jobs F G a w X v
  have each (S) (m : S ∈ L) :
      ∃ n, Detailed enc k A S (piece enc k A S) n ∧ n ≤ 2*Fintype.card V+1 := by
    obtain ⟨inc,ready⟩ := job_ready F ok m
    obtain ⟨n,h,b⟩ := detailed_piece enc tree I.onto (I.moves (cutRank_connectivity G.edge G.sym))
      I.low pos (fun x u => I.active x (inc u)) ready A
    have := card_le_card inc
    exact ⟨n,h,by omega⟩
  choose! n data using each
  refine ⟨1 + ∑ S ∈ L, n S,⟨piece enc k A,n,fun S m => (data S m).1,?_,rfl⟩,?_⟩
  · exact (use_jobs F enc A _ (fun S m => by simp only [cache,ite_eq_left m])).symm
  apply Nat.add_le_add_left
  apply (sum_le_sum (fun S m => (data S m).2)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((job_count ..).trans (Nat.add_le_add_right size 4))

def FamilyRun (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D)
    (out : PieceTable G (expand a X)) (r : ℕ) :=
  let wt := distribution t k X.card X
  let U := shortlist F T t X wt
  (listAll F t X wt).card ≤ trials k (Fintype.card V) ∧
  ∃ (_ : Nonempty ↥U) (tables : ↥U → PieceTable G (expand a X)) (n : ↥U → ℕ),
    (∀ v, JobRun F enc A X wt v.val (tables v) (n v)) ∧
    out = PieceTable.best enc (↥U) tables ∧ r = 1 + ∑ v, n v

theorem family_run (tree : Tree (cutRank G.edge) k univ)
    (I : Instance (cutRank G.edge) k a X) (same : T.small = t.small)
    (pos : 0 < k) (ne : X.Nonempty) (bound : j ≤ k) (miss : ¬ T.Suitable X)
    (live : Nonempty (Choices F T t X)) :
    ∃ r, FamilyRun F enc A T t X (minimum F enc T t X A live) r ∧
      r ≤ allowance k (Fintype.card V) := by
  classical
  let wt := distribution t k X.card X
  let U := shortlist F T t X wt
  obtain ⟨size,le,present,eq⟩ := reduced_minimum F enc A I same pos ne bound miss live
  have step (v : ↥U) := job_run F enc A tree I pos
    (T := T) (t := t) (w := wt) (v := v.val) (mem_filter.mp v.property).2
  choose n h cap using step
  refine ⟨1 + ∑ v, n v,⟨size,present,_,n,h,eq,rfl⟩,?_⟩
  unfold allowance
  apply Nat.add_le_add_left
  apply (sum_le_sum (fun v _ => cap v)).trans
  rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (le.trans size)

end Trial

end Rankwidth
end
