module

public import Rankwidth.TrialExponent
public import Rankwidth.Main

/-! The actual terminal minimum can be taken over the bounded list without changing a single table entry. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Trial
variable (F : FarRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {w : D → ℕ} {z : Pair D}

theorem best_range {I J : Type} [Nonempty I] [Nonempty J] (enc : C ↪ ℕ)
    {S : Finset V} (u : I → PieceTable G S) (v : J → PieceTable G S)
    (same : Set.range u = Set.range v) :
    PieceTable.best enc I u = PieceTable.best enc J v := by
  apply congrArg (fun r : Alternatives G S (cutRank G.edge S) S.card => r.choose enc)
  exact (Alternatives.mk.injEq ..).mpr same

theorem reduced_minimum (enc : C ↪ ℕ) (A : Bank G a)
    (I : Instance (cutRank G.edge) k a X) (same : T.small = t.small)
    (pos : 0 < k) (ne : X.Nonempty) (bound : j ≤ k) (miss : ¬ T.Suitable X)
    (live : Nonempty (Choices F T t X)) :
    let w := distribution t k X.card X
    let U := shortlist F T t X w
    (listAll F t X w).card ≤ 2^(30785*k^2)*(Fintype.card V+1)^2 ∧
    U.card ≤ (listAll F t X w).card ∧
    ∃ _ : Nonempty ↥U, minimum F enc T t X A live =
      PieceTable.best enc (↥U) (fun v => run F enc w A v.val X) := by
  classical
  let f := cutRank G.edge ∘ expand a
  have h : Connectivity f := (cutRank_connectivity G.edge G.sym).contract a
  have zero : f ∅ = 0 := by
    change cutRank G.edge (expand a ∅) = 0
    rw [show expand a ∅ = ∅ by ext; simp [mem_expand],cutRank]
    simpa using (rectangle G.edge ∅ ∅ᶜ).rank_le_card_height
  have empty : t.small ∅ := t.tiny (by simp) (zero.le.trans (Nat.zero_le _))
  have uncovered : ∀ U W, t.small U → t.small W → ¬ X ⊆ U ∪ W := by
    obtain ⟨i,e,r,eq,m⟩ := T.outside I.passive miss
    have ij : i = j := by omega
    subst i
    rw [← same,eq]
    exact m
  let w := distribution t k X.card X
  let U := shortlist F T t X w
  have good := (distribution_correct t h empty ne (le_refl X.card) bound uncovered).1
  have count := (list_bound F t good pos ne).trans (budget_bound pos bound _)
  have size := Fintype.card_le_of_surjective a I.onto
  refine ⟨count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),card_filter_le _ _,?_⟩
  obtain ⟨z,m⟩ := live.some
  obtain ⟨v,hv,_⟩ := cover_run F enc A m
  have present : Nonempty ↥U := ⟨⟨v,hv⟩⟩
  refine ⟨present,?_⟩
  unfold minimum
  apply best_range
  ext tab
  constructor
  · rintro ⟨⟨q,ok⟩,rfl⟩
    obtain ⟨r,hr,eq⟩ := cover_run F enc A ok
    exact ⟨⟨r,hr⟩,eq⟩
  · rintro ⟨⟨r,hr⟩,rfl⟩
    exact ⟨⟨r,(mem_filter.mp hr).2⟩,rfl⟩

end Trial

end Rankwidth
end
