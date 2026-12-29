module

public import Rankwidth.BuildMarkers
public import Rankwidth.Shared

/-! Budget for table operations. The leaves are tables already available on a specified family. The store rule evaluates distinct pieces once before reading them in several orders. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Bank
variable {enc : C ↪ ℕ} {f : Finset D → ℕ} {b r z d : ℕ}
  {F J : Finset (Finset D)} {A B : Bank G a} {S U : Finset D}

inductive Circuit (enc : C ↪ ℕ) (f : Finset D → ℕ) (b : ℕ) :
    Bank G a → Finset (Finset D) → (U : Finset D) → PieceTable G (expand a U) → ℕ → Prop
  | input {A : Bank G a} {F : Finset (Finset D)} {U : Finset D} (hit : U ∈ F) :
      Circuit enc f b A F U (A U) 0
  | empty {A : Bank G a} {F : Finset (Finset D)} (t : PieceTable G (expand a ∅)) :
      Circuit enc f b A F ∅ t 0
  | relax {A : Bank G a} {F : Finset (Finset D)} {U : Finset D} {t : PieceTable G (expand a U)}
      {p q : ℕ} (h : Circuit enc f b A F U t p) (le : p ≤ q) : Circuit enc f b A F U t q
  | split {A : Bank G a} {F : Finset (Finset D)} {U : Finset D} {p q : ℕ}
      (T : Finset D) (B : Bank G a) (low : f U ≤ b)
      (l : Circuit enc f b A F (U ∩ T) (B (U ∩ T)) p)
      (r : Circuit enc f b A F (U \ T) (B (U \ T)) q) :
      Circuit enc f b A F U (divide enc T B U) (1+p+q)
  | best {A : Bank G a} {F : Finset (Finset D)} {U : Finset D}
      (I : Type) [Fintype I] [Nonempty I] (t : I → PieceTable G (expand a U)) (q : ℕ)
      (low : f U ≤ b) (each : ∀ i, Circuit enc f b A F U (t i) q) :
      Circuit enc f b A F U (PieceTable.best enc I t) (1+Fintype.card I*(1+q))
  | group [Fintype D] {A : Bank G a} {F : Finset (Finset D)} {U : Finset D}
      (c : D → Finset D) {w : ℕ} (ok : CanJoin G a U c w)
      (rank : f U ≤ b) (width : w ≤ b)
      (hits : ∀ i ∈ U.image c, U ∩ expand c {i} ∈ F) :
      Circuit enc f b A F U (groups enc A U c ok) 1
  | store {A : Bank G a} {F : Finset (Finset D)} {U : Finset D}
      {t : PieceTable G (expand a U)} {q : ℕ} (B : Bank G a) (J : Finset (Finset D))
      (n : Finset D → ℕ) (parts : ∀ S ∈ J, Circuit enc f b A F S (B S) (n S))
      (rest : Circuit enc f b B J U t q) : Circuit enc f b A F U t ((∑ S ∈ J, n S) + q)

omit [Fintype D] in
theorem divide_cost {T : Finset D} (low : f U ≤ b)
    (ok : ∀ x ∈ U, Circuit enc f b A F (side U T x) (B (side U T x)) ((side U T x).card*r)) :
    Circuit enc f b A F U (divide enc T B U) (U.card*(1+r)) := by
  rcases U.eq_empty_or_nonempty with h|ne
  · subst U; exact (Circuit.empty _).relax (Nat.zero_le _)
  have both (P : Finset D) (e : P = U ∩ T ∨ P = U \ T) :
      Circuit enc f b A F P (B P) (P.card*r) := by
    rcases P.eq_empty_or_nonempty with h|⟨x,m⟩
    · subst P; exact (Circuit.empty _).relax (Nat.zero_le _)
    rcases e with rfl|rfl
    · obtain ⟨hit,z⟩ := mem_inter.mp m
      have v := ok x hit
      rwa [show side U T x = U ∩ T from ite_eq_left z] at v
    obtain ⟨hit,z⟩ := mem_sdiff.mp m
    have v := ok x hit
    rwa [show side U T x = U \ T from ite_eq_right z] at v
  apply (Circuit.split T B low (both _ (.inl rfl)) (both _ (.inr rfl))).relax
  have eq := card_inter_add_card_sdiff U T
  rw [mul_add,mul_one,add_assoc,← add_mul,eq]
  exact Nat.add_le_add_right (card_pos.mpr ne) _

omit [Fintype D] in
theorem test_cost (L : List (Finset D)) (low : f U ≤ b)
    (safe : ∀ T ∈ L, Safe f U T)
    (ok : ∀ x ∈ U, Circuit enc f b A F (cell U L.toFinset x) (B (cell U L.toFinset x)) 0) :
    Circuit enc f b A F U (tests enc L B U) (U.card*L.length) := by
  induction L generalizing U with
  | nil =>
    rcases U.eq_empty_or_nonempty with e|⟨x,m⟩
    · subst U; exact (Circuit.empty _).relax (Nat.zero_le _)
    have v := ok x m
    rw [show cell U ([] : List (Finset D)).toFinset x = U by ext; simp [cell]] at v
    simpa [tests] using v
  | cons T L ih =>
    rw [tests,List.length_cons,add_comm L.length]
    apply divide_cost low
    intro x h
    have sub : side U T x ⊆ U := fun _ m => ((side_spec ..).mp m).1
    have bd := safe T (by simp) U (Subset.refl _)
    apply ih
    · rcases side_shape U T x with e|e <;> rw [e] <;> omega
    · exact fun P p Y y => safe P (List.mem_cons_of_mem _ p) _ (y.trans sub)
    intro y m
    obtain ⟨hy,e⟩ := (side_spec ..).mp m
    have eq : cell (side U T x) L.toFinset y = cell U (T :: L).toFinset y := by
      rw [List.toFinset_cons,cell_insert]
      ext z
      simp only [side_spec,cell,mem_filter,e]
      tauto
    rw [eq]
    exact ok y hy

end Bank

end Rankwidth
end
