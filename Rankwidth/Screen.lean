module

public import Rankwidth.MetricBatch
public import Rankwidth.VoteRun

/-! Screen candidates by one readiness query for each distinct piece. A row candidate needs just a nonempty residual in addition, since its span guarantees all union bounds. -/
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

open Trial Classical
variable (F : DistanceRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
    {t : Tangle (cutRank G.edge ∘ expand a) j} {w : D → ℕ}

def Accept (T : Terminal (cutRank G.edge ∘ expand a) k (j+1)) (X : Finset D)
    (w : D → ℕ) (v : Data D V) :=
  (∀ S ∈ jobs F.rule G a w X v, Ready T S) ∧
  (∀ B, v.2 = .inr B → (expand a (X \ covered v.1)).Nonempty)

theorem screen (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D) (w : D → ℕ) :
    (listAll F.rule t X w).filter (Accept F T X w) = shortlist F.rule T t X w := by
  apply filter_congr
  intro v hit
  constructor
  · obtain ⟨z,m,tail⟩ := mem_biUnion.mp hit
    rcases mem_union.mp tail with u|u
    · obtain ⟨S,sub,rfl⟩ := mem_image.mp u
      simp only [Accept,jobs,tails,forall_mem_insert,mem_singleton,forall_eq]
      rintro ⟨⟨l,r,h,g⟩,_⟩
      exact ⟨m,l,r,(mem_filter.mp sub).2,h,g⟩
    obtain ⟨B,sub,rfl⟩ := mem_image.mp u
    intro ok
    have bd : B.card ≤ 2*k := by
      obtain ⟨u,_,rfl⟩ := mem_image.mp sub
      apply card_biUnion_le.trans
      apply le_trans (b := ∑ _ : Fin (2*k), (1 : ℕ))
      · apply sum_le_sum
        intro i _
        split <;> simp
      simp
    refine ⟨m,ok.1 _ (mem_insert_self ..),ok.1 _ (mem_insert_of_mem (mem_insert_self ..)),
      bd,join_of_rows F.rule G a _ w bd (ok.2 B rfl),?_⟩
    intro i hi
    exact ok.1 _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi)))
  intro h
  refine ⟨fun S y => (job_ready F.rule h y).2,?_⟩
  rcases v with ⟨z,S|B⟩
  · simp
  exact fun _ _ => h.2.2.2.2.1.1

def checks (G : Graph V C) (a : V → D) (w : D → ℕ) (X : Finset D) (v : Data D V) :=
  1 + (jobs F.rule G a w X v).card

theorem screen_bound (s : Fits k (Fintype.card V) b) (sz : Fintype.card D ≤ Fintype.card V)
    (sz' : (listAll F.rule t X w).card ≤ b) :
    ∑ v ∈ listAll F.rule t X w, checks F G a w X v ≤ b^3 := by
  apply Fits.sum sz'
  intro v _
  apply (Nat.add_le_add_left (job_count F.rule G a w X v) 1).trans
  have u := (card_le_univ X).trans (sz.trans (Nat.le_of_succ_le s.size))
  nlinarith [s.four]

end High

end Rankwidth
end
