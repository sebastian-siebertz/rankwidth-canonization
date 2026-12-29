module

public import Rankwidth.Penalty
public import Rankwidth.Comparison
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Section 7.2. The actual iteration and the stopping test use only
integers. A vote at a vertex is a winning pair which misses that vertex. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Weight
open Finset
variable {V : Type} [DecidableEq V] {X H : Finset V} {w : V → ℕ}
  {F : Finset (Pair V)} {B k : ℕ}

def total (X : Finset V) (w : V → ℕ) := ∑ x ∈ X, w x
def votes (F : Finset (Pair V)) (x : V) := (F.filter fun z => x ∉ covered z).card
def uncovered (X : Finset V) (w : V → ℕ) (F : Finset (Pair V)) :=
  ∑ x ∈ X, w x * votes F x

def update (F : Finset (Pair V)) (w : V → ℕ) (x : V) :=
  w x * (8*F.card + votes F x)

def Stop (B : ℕ) (X : Finset V) (w : V → ℕ) (F : Finset (Pair V)) :=
  7 * F.card * total X w ≤ 8*B * uncovered X w F

theorem update_total (X : Finset V) (w : V → ℕ) (F : Finset (Pair V)) :
    total X (update F w) = total X w * (8*F.card) + uncovered X w F := by
  simp only [total,update,Nat.mul_add,sum_add_distrib,sum_mul,uncovered]

theorem vote_sum (X : Finset V) (w : V → ℕ) (F : Finset (Pair V)) :
    uncovered X w F = ∑ z ∈ F, missing X w (covered z) := by
  unfold uncovered
  have eq (x) : w x * votes F x = ∑ z ∈ F, if x ∉ covered z then w x else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter]
  have e : X.filter (fun x => x ∉ covered z) = X \ covered z := by ext; simp
  rw [e]; rfl

theorem vote_lower (miss : ∀ z ∈ F, ¬ H ⊆ covered z) :
    F.card ≤ ∑ x ∈ H, votes F x := by
  have e := vote_sum H (fun _ => 1) F
  simp only [uncovered,one_mul,missing,sum_const,nsmul_eq_mul,mul_one] at e
  rw [e]
  calc
    _ = ∑ _ ∈ F, 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro z m
      obtain ⟨x,hx,out⟩ := not_subset.mp (miss z m)
      exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,out⟩⟩

def scaled (B k : ℕ) (w : V → ℕ) (x : V) := 32*B*(k+1)*w x

variable [Fintype V] {j : ℕ} {f : Finset V → ℕ} (t : Tangle f j)

def best (k B : ℕ) (X : Finset V) (w : V → ℕ) :=
  winners t X (scaled B k w) (total X w)

theorem best_live (small : t.small ∅) (X : Finset V) (w : V → ℕ) (k B : ℕ) :
    (best t k B X w).Nonempty := winners_live small _ _ _

theorem best_bound (h : Connectivity f) (pos : 0 < total X w) (b : 0 < B)
    (support : ∀ x ∉ X, w x = 0) :
    (best t k B X w).card ≤ ((j+1)*(32*B*(k+1))^j)^2 := by
  have eq : ∑ x, scaled B k w x = 32*B*(k+1)*total X w := by
    unfold scaled total
    rw [← mul_sum,← sum_subset (subset_univ X) (fun x _ hx => support x hx)]
  apply winners_bound t X h pos _ eq.le
  rw [eq]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem miss_bound (bound : j ≤ k) {z y : Pair V} (a : z ∈ best t k B X w)
    (ay : allowed t y) :
    16*B * missing X w (covered z) ≤ 16*B * missing X w (covered y) + total X w := by
  classical
  obtain ⟨_,_,opt⟩ := mem_filter.mp a
  have c := (opt y ay).1
  have q (S) : missing X (scaled B k w) S = 32*B*(k+1)*missing X w S := by
    simp only [missing,scaled,mul_sum]
  unfold charge at c
  rw [q,q] at c
  have cap : f y.1 + f y.2 ≤ 2*(k+1) := by
    have := t.low _ ay.1
    have := t.low _ ay.2
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(k+1) by omega)
  nlinarith only [c,Nat.mul_le_mul_left (total X w) cap,
    Nat.zero_le (total X w * (f z.1 + f z.2))]

theorem at_stop (small : t.small ∅) (bound : j ≤ k) (done : Stop B X w (best t k B X w))
    {y : Pair V} (ay : allowed t y) :
    13*total X w ≤ 16*B*missing X w (covered y) := by
  let F := best t k B X w
  have le := sum_le_sum (s := F) (fun z hz => miss_bound t bound hz ay)
  rw [← mul_sum,← vote_sum,sum_const,nsmul_eq_mul] at le
  have pos := card_pos.mpr (best_live t small X w k B)
  apply Nat.le_of_mul_le_mul_left _ pos
  change 7 * F.card * total X w ≤ 8*B*uncovered X w F at done
  change F.card * _ ≤ F.card * _
  linarith

def iterate (k B : ℕ) (X : Finset V) : ℕ → (V → ℕ) → V → ℕ
  | 0,w => w
  | r+1,w => by
    classical
    let F := best t k B X w
    exact if Stop B X w F then w else iterate k B X r (update F w)

end Rankwidth.Weight
end
