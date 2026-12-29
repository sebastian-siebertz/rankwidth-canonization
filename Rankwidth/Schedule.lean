module

public import Rankwidth.TerminalTree

/-! Scheduling the full hierarchy, with its actual contracted
instances and a terminal plan at every leaf. The cost counted here
is the number of calls on tangles. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D C : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : Graph V C} {a : V → D} {X : Finset D} {k : ℕ}

inductive Schedule (G : Graph V C) (k : ℕ) :
    ∀ {D : Type} [Fintype D] [DecidableEq D], (V → D) → Finset D → ℕ → Prop
  | finish {D : Type} [Fintype D] [DecidableEq D] {a : V → D} {X : Finset D}
      (I : Instance (cutRank G.edge) k a X)
      (stop : ∀ i ≤ k, ∀ U, ¬ Distinguishes (cutRank G.edge ∘ expand a) i U)
      {p : ℕ} (T : Terminal (cutRank G.edge ∘ expand a) k p) (height : p ≤ k+1)
      (plan : T.Suitable X ∨ ∃ j, ∃ eq : p = j+1,
        Plan (eq ▸ T : Terminal (cutRank G.edge ∘ expand a) k (j+1)) X)
      (resolved : ∃ r, TerminalTree T X r ∧ r ≤ 2*X.card) : Schedule G k a X 1
  | fork {D : Type} [Fintype D] [DecidableEq D] {a : V → D} {X : Finset D}
      (I : Instance (cutRank G.edge) k a X)
      {j : ℕ} (bound : j ≤ k) (first : ∀ i < j, ∀ U, ¬ Distinguishes (cutRank G.edge ∘ expand a) i U)
      (F : Finset (Finset D)) (live : F.Nonempty)
      (exactly : ∀ E, E ∈ F ↔ Chosen (cutRank G.edge ∘ expand a) j E ∧ E ⊆ X)
      (P : PiecesOf X (merged X F)) (n : Finset D → ℕ) (m : ℕ)
      (inside : ∀ E ∈ F, Schedule G k ((singles_partition E).contract a)
        (PiecesOf.region E (singles E)) (n E))
      (middle : Schedule G k (P.contract a) (PiecesOf.region X (merged X F)) m) :
      Schedule G k a X (1 + (m + ∑ E ∈ F, n E))

def Predictions (M : Matrix V V Bit) (k : ℕ) :=
  ∀ {D : Type} [Fintype D] [DecidableEq D], ∀ a : V → D, FarLemma M a k

theorem schedule_exists (G : Graph V C)
    (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k) (far : Predictions G.edge k)
    (I : Instance (cutRank G.edge) k a X) (large : 2 ≤ X.card) :
    ∃ n, Schedule G k a X n ∧ Calls (X.card-1) n := by
  classical
  have sym := G.sym
  have h := cutRank_connectivity G.edge sym
  suffices aux : ∀ s : ℕ, ∀ {D : Type} [Fintype D] [DecidableEq D] (a : V → D) (X : Finset D),
      X.card = s → Instance (cutRank G.edge) k a X → 2 ≤ X.card →
      ∃ n, Schedule G k a X n ∧ Calls (X.card-1) n from aux _ a X rfl I large
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro D _ _ a X sz I large
    let f := cutRank G.edge ∘ expand a
    have conn : Connectivity f := h.contract a
    by_cases stop : ∀ i ≤ k, ∀ U, ¬ Distinguishes f i U
    · obtain ⟨p,bd,⟨T⟩⟩ := terminal_exists conn stop
      have ne : X.Nonempty := card_pos.mp (by omega)
      have cap := (card_le_univ X).trans (Fintype.card_le_of_surjective a I.onto)
      have plan := terminal_call sym tree I.onto I.passive I.active I.outside I.low T bd pos ne cap (far a)
      exact ⟨1,.finish I stop T bd plan (fill_terminal tree pos I T plan),.leaf (by omega)⟩
    push Not at stop
    let J := (range (k+1)).filter fun i => ∃ U, Distinguishes f i U
    obtain ⟨i,ik,u,du⟩ := stop
    have nonempty : J.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),u,du⟩⟩
    let j := J.min' nonempty
    obtain ⟨low,E,d⟩ := mem_filter.mp (J.min'_mem nonempty)
    have bound : j ≤ k := Nat.le_of_lt_succ (mem_range.mp low)
    have first (i) (lt : i < j) (U) (diff : Distinguishes f i U) : False :=
      lt.not_ge (J.min'_le i (mem_filter.mpr ⟨mem_range.mpr (by omega),U,diff⟩))
    have full (U) (diff : Distinguishes f j U) : j ≤ f U := by
      by_contra! less
      obtain ⟨⟨l,m⟩,r,n⟩ := diff
      exact first _ less U ⟨⟨l.truncate conn _ less.le,le_rfl,m⟩,
        r.truncate conn _ less.le,fun h => n h.2⟩
    let F := X.powerset.filter (Chosen f j)
    have exactF (U) : U ∈ F ↔ Chosen f j U ∧ U ⊆ X := by simp [F,and_comm]
    obtain ⟨U,sub,c⟩ := chosen_exists I.passive d
    have live : F.Nonempty := ⟨U,(exactF U).mpr ⟨c,sub⟩⟩
    have chosen := fun B => (exactF B).mp
    obtain ⟨lo,lt,_⟩ := central_bound conn I.passive live full chosen
    obtain ⟨P,mid,count⟩ := I.middle h full bound chosen
    obtain ⟨m,sch,rec⟩ := ih _ (lt.trans_eq sz) _ _ count mid (by rwa [count])
    rw [count] at rec
    have each (B) (mem : B ∈ F) : ∃ n, Schedule G k ((singles_partition B).contract a)
        (PiecesOf.region B (singles B)) n ∧ Calls (B.card-1) n := by
      obtain ⟨ch,inc⟩ := chosen B mem
      obtain ⟨two,small⟩ := ch.proper conn I.passive inc
      have eq := (PiecesOf.region_card (S := B)).trans (singles_size B)
      obtain ⟨n,l,r⟩ := ih _ ((card_lt_card small).trans_eq sz) _ _ eq
        (I.inner h first bound ch inc) (by rwa [eq])
      exact ⟨n,l,by rwa [eq] at r⟩
    choose! n cases using each
    exact ⟨_,.fork I bound first F live exactF P n m (fun B mem => (cases B mem).1) sch,
      Calls.tangles conn I.passive live full chosen n (fun B mem => (cases B mem).2) rec⟩

end Rankwidth
end
