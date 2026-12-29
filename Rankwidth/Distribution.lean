module

public import Rankwidth.Potential

/-! Termination, integer rounding and the mass guarantee of Lemma 7.3.
The fuel is a convenient integer upper bound. The sharper logarithmic
estimate follows directly from the bound for any unfinished run. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Weight
open Finset Real
variable {V : Type} [DecidableEq V] {X H : Finset V} {w : V → ℕ}
  {F : Finset (Pair V)} {B k n : ℕ}

def Positive (X : Finset V) (w : V → ℕ) :=
  (∀ x ∈ X, 0 < w x) ∧ ∀ x ∉ X, w x = 0

omit [DecidableEq V] in
theorem Positive.total_pos (p : Positive X w) (ne : X.Nonempty) : 0 < total X w :=
  sum_pos p.1 ne

theorem Positive.step (p : Positive X w) (live : F.Nonempty) : Positive X (update F w) := by
  constructor
  · intro x hx
    have := card_pos.mpr live
    exact Nat.mul_pos (p.1 x hx) (by omega)
  · intro x hx; simp [update,p.2 x hx]

def round (n : ℕ) (X : Finset V) (w : V → ℕ) (x : V) :=
  (4*n*w x + total X w - 1) / total X w

omit [DecidableEq V] in
theorem round_point (live : 0 < total X w) (n : ℕ) (x : V) :
    4*n*w x ≤ round n X w x * total X w ∧
    round n X w x * total X w ≤ 4*n*w x + total X w := by
  let a := 4*n*w x + total X w - 1
  have eq := Nat.div_add_mod' a (total X w)
  have := Nat.mod_lt a live
  unfold round
  dsimp [a] at eq this
  omega

omit [DecidableEq V] in
theorem rounded_total (cap : X.card ≤ n) (live : 0 < total X w) :
    total X (round n X w) ≤ 5*n := by
  have p := sum_le_sum (s := X) (fun x _ => (round_point live n x).2)
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at p
  apply Nat.le_of_mul_le_mul_right _ live
  unfold total at *
  nlinarith only [p,Nat.mul_le_mul_right (∑ i ∈ X, w i) cap]

theorem rounded_mass (cap : X.card ≤ n) (live : 0 < total X w)
    (S : Finset V) (old : 13*total X w ≤ 16*B*missing X w S) :
    total X (round n X w) ≤ 2*B*missing X (round n X w) S := by
  have r := rounded_total cap live
  have p := sum_le_sum (s := X \ S) (fun x _ => (round_point live n x).1)
  rw [← sum_mul,← mul_sum] at p
  apply Nat.le_of_mul_le_mul_right _ live
  unfold missing at old ⊢
  nlinarith only [Nat.mul_le_mul_right (total X w) r,Nat.mul_le_mul_left n old,
    Nat.mul_le_mul_left B p,Nat.zero_le (n*total X w)]

variable [Fintype V] {j : ℕ} {f : Finset V → ℕ} (t : Tangle f j)

theorem run_bound (small : t.small ∅) (ne : X.Nonempty) (sub : H ⊆ X) (size : H.card ≤ B)
    (miss : ∀ S T, t.small S → t.small T → ¬ H ⊆ S ∪ T)
    (r : ℕ) (p : Positive X w) :
    let z := iterate t k B X r w
    Positive X z ∧ (¬ Stop B X z (best t k B X z) →
      potential X H w + (r : ℝ)/128 ≤ 0) := by
  classical
  induction r generalizing w with
  | zero =>
    exact ⟨p,fun _ => by simpa using potential_le sub p.1⟩
  | succ r ih =>
    rw [iterate]
    dsimp only
    split
    · next done => exact ⟨p,fun no => (no done).elim⟩
    · next go =>
      have live := best_live t small X w k B
      have step := progress sub p.1 (p.total_pos ne) (card_pos.mpr live) size
        (fun z hz => by
          obtain ⟨_,⟨a,b⟩,_⟩ := mem_filter.mp hz
          exact miss _ _ a b) go
      obtain ⟨p',bonus⟩ := ih (p.step live)
      refine ⟨p',fun no => ?_⟩
      specialize bonus no
      push_cast
      linarith

def ones (X : Finset V) (x : V) := if x ∈ X then 1 else 0
def fuel (X : Finset V) (B : ℕ) := 128*B*X.card + 1
def finalWeights (k B : ℕ) (X : Finset V) := iterate t k B X (fuel X B) (ones X)

theorem terminate (h : Connectivity f) (small : t.small ∅) (ne : X.Nonempty) (k : ℕ)
    (miss : ∀ S T, t.small S → t.small T → ¬ X ⊆ S ∪ T) :
    let B := 4^(j+1)
    let w := finalWeights t k B X
    Positive X w ∧ Stop B X w (best t k B X w) := by
  intro B w
  obtain ⟨S,sub,sz,cover⟩ := t.comparison h X miss
  have init : Positive X (ones X) := by
    constructor <;> intro i hi <;> simp [ones,hi]
  obtain ⟨p,le⟩ := run_bound (k := k) t small ne sub sz cover (fuel X B) init
  refine ⟨p,?_⟩
  by_contra no
  specialize le no
  have e : total X (ones X) = X.card := by
    unfold total ones
    rw [sum_ite_of_true (fun _ hx => hx)]
    simp
  have phi : potential X S (ones X) = -(S.card : ℝ) * log X.card := by
    unfold potential
    rw [e]
    have eq (x) (hx : x ∈ S) : log (ones X x) - log (X.card : ℝ) = -log X.card := by
      simp [ones,sub hx]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,neg_mul,mul_neg]
  have low : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr ne
  have cmp : (S.card : ℝ) ≤ B := by exact_mod_cast (show S.card ≤ B from sz)
  have bound := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos low) (Nat.cast_nonneg (α := ℝ) S.card)
  rw [phi] at le
  unfold fuel at le
  push_cast at le
  nlinarith [mul_le_mul_of_nonneg_right cmp low.le,Nat.cast_nonneg (α := ℝ) S.card]

def distribution (k n : ℕ) (X : Finset V) :=
  round n X (finalWeights t k (4^(j+1)) X)

theorem distribution_correct (h : Connectivity f) (small : t.small ∅) (ne : X.Nonempty)
    (cap : X.card ≤ n) (bound : j ≤ k)
    (miss : ∀ S T, t.small S → t.small T → ¬ X ⊆ S ∪ T) :
    let mu := distribution t k n X
    Positive X mu ∧ total X mu ≤ 5*n ∧
      ∀ S T, t.small S → t.small T → total X mu ≤ 2*4^(j+1)*missing X mu (S ∪ T) := by
  let w := finalWeights t k (4^(j+1)) X
  obtain ⟨p,stop⟩ := terminate t h small ne k miss
  have live : 0 < total X w := p.total_pos ne
  refine ⟨⟨?_,?_⟩,rounded_total cap live,fun S T s u => rounded_mass cap live _
    (at_stop t small bound stop (y := (S,T)) ⟨s,u⟩)⟩
  · intro x hx
    have pn := (card_pos.mpr ne).trans_le cap
    have pw : 0 < w x := p.1 x hx
    have lo := (round_point live n x).1
    change 0 < round n X w x
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,zero_mul] at lo
    exact (by positivity : 0 < 4*n*w x).not_ge lo
  · intro x hx
    change round n X w x = 0
    have z : w x = 0 := p.2 x hx
    unfold round
    rw [z,mul_zero,zero_add]
    exact Nat.div_eq_of_lt (by omega)

end Rankwidth.Weight
end
