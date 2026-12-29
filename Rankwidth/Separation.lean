module

public import Rankwidth.Balance
public import Rankwidth.Hierarchy

/-! From the list of tangles and their short witnesses to the exact
sets contracted in a recursive call, or the unique terminal orientation. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {j k : ℕ}

def Tangle.truncate (t : Tangle f j) (h : Connectivity f) (i : ℕ) (le : i ≤ j) : Tangle f i where
  small S := f S ≤ i ∧ t.small S
  low _ a := a.1
  orient S low := by
    have q := t.orient S (low.trans le)
    have : f Sᶜ ≤ i := by rwa [h.symm]
    simp [this,low,q]
  single x low := ⟨low,t.single x (low.trans le)⟩
  three _ _ _ a b c := t.three _ _ _ a.2 b.2 c.2

theorem terminal_exists (h : Connectivity f)
    (unique : ∀ i ≤ k, ∀ S, ¬ Distinguishes f i S) :
    ∃ p ≤ k+1, Nonempty (Terminal f k p) := by
  classical
  let I := (range (k+1)).filter (fun i => Nonempty (Tangle f i))
  have mem (i) : i ∈ I ↔ i ≤ k ∧ Nonempty (Tangle f i) := by simp [I]
  by_cases any : I.Nonempty
  · let j := I.max' any
    obtain ⟨le,⟨t⟩⟩ := (mem j).mp (I.max'_mem any)
    refine ⟨j+1,by omega,⟨⟨t.small,fun S s => Nat.lt_succ_of_le (t.low S s),
      fun S low => t.orient S (Nat.le_of_lt_succ low),?_,?_,?_,?_⟩⟩⟩
    · exact fun _ _ _ a b l sub => t.cover a b (Nat.le_of_lt_succ l) sub
    · intro i l z S low
      let u := t.truncate h i (by omega)
      have same : u.small S ↔ z.small S := by
        constructor
        · intro a; by_contra b
          exact unique i (by omega) S ⟨⟨u,a⟩,z,b⟩
        · intro a; by_contra b
          exact unique i (by omega) S ⟨⟨z,a⟩,u,b⟩
      simpa only [u,Tangle.truncate,low,true_and] using same
    · intro l z
      have q : j + 1 ≤ j := I.le_max' _ ((mem _).mpr ⟨l,⟨z⟩⟩)
      omega
    · intro i e
      obtain rfl : j = i := by omega
      exact ⟨t,rfl⟩
  · refine ⟨0,by omega,⟨⟨fun _ => False,by simp,by simp,by simp,by simp,?_,by simp⟩⟩⟩
    exact fun l z => any ⟨0,(mem 0).mpr ⟨l,⟨z⟩⟩⟩

/-- All information needed from a list of short tangle witnesses. -/
def Witnesses (t : Tangle f j) (W : Finset (Finset V)) :=
  ∀ S, f S ≤ j → (¬ t.small S ↔ ∃ U ∈ W, U ⊆ S)

def Feasible (U W banned S : Finset V) :=
  U ⊆ S ∧ Disjoint S (W ∪ banned)

structure MinSeparator (f : Finset V → ℕ) (U W banned S : Finset V) : Prop where
  ok : Feasible U W banned S
  opt : ∀ Y, Feasible U W banned Y → f S ≤ f Y
  tie : ∀ Y, Feasible U W banned Y → f Y = f S → S.card ≤ Y.card

variable {U W B S : Finset V}

theorem separator_exists (feas : Feasible U W B S) :
    ∃ D, MinSeparator f U W B D := by
  classical
  let F := univ.filter (Feasible U W B)
  have m (Y) : Y ∈ F ↔ Feasible U W B Y := by simp [F]
  obtain ⟨C,c,lo⟩ := F.exists_min_image f ⟨S,(m _).mpr feas⟩
  let J := F.filter fun Y => f Y = f C
  obtain ⟨D,d,tie⟩ := J.exists_min_image Finset.card ⟨C,mem_filter.mpr ⟨c,rfl⟩⟩
  obtain ⟨d',eq⟩ := mem_filter.mp d
  exact ⟨D,(m _).mp d',fun Y y => eq.trans_le (lo Y ((m _).mpr y)),
    fun Y y e => tie Y (mem_filter.mpr ⟨(m _).mpr y,e.trans eq⟩)⟩

theorem MinSeparator.least (m : MinSeparator f U W B S) (h : Connectivity f)
    {Y : Finset V} (ok : Feasible U W B Y) (le : f Y ≤ f S) : S ⊆ Y := by
  have a : Feasible U W B (S ∪ Y) :=
    ⟨m.ok.1.trans subset_union_left,disjoint_union_left.mpr ⟨m.ok.2,ok.2⟩⟩
  have b : Feasible U W B (S ∩ Y) :=
    ⟨subset_inter m.ok.1 ok.1,Disjoint.mono_left inter_subset_left m.ok.2⟩
  have := h.submod S Y
  have := m.opt _ a
  have := m.opt _ b
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (m.tie _ b (by omega)))

variable (lists : Tangle f j → Finset (Finset V))

def Candidate (B S : Finset V) :=
  f S = j ∧ ∃ t u : Tangle f j, ∃ U ∈ lists t, ∃ W ∈ lists u, MinSeparator f U W B S

variable (h : Connectivity f) (valid : ∀ t, Witnesses t (lists t))
include h valid

theorem witness_distinguishes {t u : Tangle f j} (a : U ∈ lists t) (b : W ∈ lists u)
    (ok : Feasible U W B S) (low : f S ≤ j) : Distinguishes f j S := by
  have sub : W ⊆ Sᶜ := fun _ m => mem_compl.mpr (fun n =>
    disjoint_left.mp ok.2 n (mem_union_left _ m))
  have no := (valid u Sᶜ (by rwa [h.symm])).mpr ⟨W,b,sub⟩
  exact ⟨⟨u,by by_contra n; exact no ((u.orient S low).mpr n)⟩,
    t,(valid t S low).mpr ⟨U,a,ok.1⟩⟩

theorem candidate_sound (m : Candidate lists B S) :
    Distinguishes f j S ∧ Disjoint S B := by
  obtain ⟨eq,_,_,_,a,_,b,r⟩ := m
  exact ⟨witness_distinguishes lists h valid a b r.ok eq.le,
    Disjoint.mono_right subset_union_right r.ok.2⟩

variable (first : ∀ Y, Distinguishes f j Y → j ≤ f Y)
include first

theorem candidate_below (d : Distinguishes f j S) (allow : Disjoint S B) :
    ∃ Y ⊆ S, Candidate lists B Y := by
  obtain ⟨⟨u,a⟩,t,b⟩ := d
  have low := u.low S a
  have order := first S ⟨⟨u,a⟩,t,b⟩
  obtain ⟨U,l,p⟩ := (valid t S low).mp b
  obtain ⟨W,r,q⟩ := (valid u Sᶜ (by rwa [h.symm])).mp
    (fun z => (u.orient S low).mp z a)
  have ok : Feasible U W B S := ⟨p,disjoint_union_right.mpr
    ⟨disjoint_left.mpr (fun _ x y => mem_compl.mp (q y) x),allow⟩⟩
  obtain ⟨Y,m⟩ := separator_exists (f := f) ok
  have le := (m.opt S ok).trans low
  have ge := first Y (witness_distinguishes lists h valid l r m.ok le)
  exact ⟨Y,m.least h ok (by omega),le_antisymm le ge,t,u,U,l,W,r,m⟩

theorem minimal_candidates :
    (Candidate lists B S ∧ ∀ Y, Y ⊂ S → ¬ Candidate lists B Y) ↔
      Chosen f j S ∧ Disjoint S B := by
  constructor
  · rintro ⟨m,least⟩
    obtain ⟨d,allow⟩ := candidate_sound lists h valid m
    refine ⟨⟨d,?_⟩,allow⟩
    intro Y less diff
    obtain ⟨Z,sub,c⟩ := candidate_below lists h valid first diff (Disjoint.mono_left less.1 allow)
    exact least Z ⟨sub.trans less.1,fun rev => less.2 (rev.trans sub)⟩ c
  · rintro ⟨c,allow⟩
    obtain ⟨Y,sub,m⟩ := candidate_below lists h valid first c.diff allow
    have e : Y = S := by
      by_contra ne
      exact c.minimal Y (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
        (candidate_sound lists h valid m).1
    exact ⟨e ▸ m,fun Z less cand => c.minimal Z less (candidate_sound lists h valid cand).1⟩

end Rankwidth
end
