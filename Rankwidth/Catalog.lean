module

public import Rankwidth.ShortenLists
public import Rankwidth.TreeSplice

/-! Use a fixed answer to the witness questions as the output for each tangle. As a result duplicate lists from the two contractions agree after shortening. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open Tangle

open Slots

abbrev Lists (V : Type) := Finset (Finset (Finset V))

def code (t : Tangle f j) := read f (allSmall t) (2*j+1) ∅ ∅

def compress (f : Finset V → ℕ) (j : ℕ) (W : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact read f (univ.filter fun S => f S ≤ j ∧ ¬ ∃ U ∈ W, U ⊆ S) (2*j+1) ∅ ∅

theorem compress_eq {t : Tangle f j} {W : Finset (Finset V)} (ok : Witnesses t W) :
    compress f j W = code t := by
  classical
  have eq : (univ.filter fun S => f S ≤ j ∧ ¬ ∃ U ∈ W, U ⊆ S) = allSmall t := by
    ext S
    simp only [allSmall,mem_filter,mem_univ,true_and]
    by_cases low : f S ≤ j
    · simp [← ok S low,low]
    exact iff_of_false (fun h => low h.1) (fun m => low (t.low _ m))
  unfold compress code
  rw [eq]

def Full (f : Finset V → ℕ) (j : ℕ) (L : Lists V) :=
  ∀ W, W ∈ L ↔ ∃ t : Tangle f j, code t = W

theorem Full.size (h : Connectivity f) (zero : f ∅ = 0) {L : Lists V} (good : Full f j L) :
    L.card ≤ max 1 (Fintype.card V - 2) := by
  obtain ⟨U,_,all,bound,_⟩ := Tangle.catalogue h zero j
  have sub : L ⊆ U.image code := by
    intro W m
    obtain ⟨t,rfl⟩ := (good W).mp m
    exact mem_image.mpr ⟨t,all t,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans bound)

def base (h : Connectivity f) (j : ℕ) : Lists V :=
  (prefixes f j (tests h j)).image fun K => compress f j (read f K (2*j+1) ∅ ∅)

theorem base_full (h : Connectivity f) (zero : f ∅ = 0) (j : ℕ) : Full f j (base h j) := by
  intro W
  constructor
  · intro m
    obtain ⟨K,k,rfl⟩ := mem_image.mp m
    obtain ⟨t,⟨_,ok⟩,_⟩ := output h zero k
    exact ⟨t,(compress_eq ok).symm⟩
  rintro ⟨t,rfl⟩
  have m : smallTests h t ∈ prefixes f j (tests h j) := prefix_iff.mpr ⟨t,rfl⟩
  exact mem_image.mpr ⟨_,m,compress_eq ((oracle h zero t).witnesses h zero).1⟩

def up (f : Finset V → ℕ) (j : ℕ) (B : Finset V) (C : Finset (Finset V))
    (L : Lists (Ground B)) := L.image fun W => compress f j (replacements W C)

theorem up_iff (h : Connectivity f) (zero : f ∅ = 0) (g : Titanic f B) (a : Titanic f Bᶜ)
    {C : Finset (Finset V)} (cert : Certs f B C) {L : Lists (Ground B)}
    (full : Full (contracted f B) j L) (W : Finset (Finset V)) :
    W ∈ up f j B C L ↔ ∃ t : Tangle (contracted f B) j, code (lift h g a t) = W := by
  have z : contracted f B ∅ = 0 := by simp [contracted,expand,zero]
  have ok (t : Tangle (contracted f B) j) : compress f j (replacements (code t) C) =
      code (lift h g a t) :=
    compress_eq (lift_witnesses h g a (shorten (h.contract _) z t).1 cert)
  constructor
  · intro m
    obtain ⟨U,u,rfl⟩ := mem_image.mp m
    obtain ⟨t,rfl⟩ := (full U).mp u
    exact ⟨t,(ok t).symm⟩
  rintro ⟨t,rfl⟩
  exact mem_image.mpr ⟨_,(full _).mpr ⟨t,rfl⟩,ok t⟩

theorem combine (h : Connectivity f) (zero : f ∅ = 0) (g : Titanic f B) (a : Titanic f Bᶜ)
    {C D : Finset (Finset V)} (c : Certs f B C) (d : Certs f Bᶜ D)
    {L : Lists (Ground B)} {R : Lists (Ground Bᶜ)}
    (l : Full (contracted f B) j L) (r : Full (contracted f Bᶜ) j R) :
    Full f j (up f j B C L ∪ up f j Bᶜ D R) := by
  intro W
  rw [mem_union,up_iff h zero g a c l,up_iff h zero a (by rwa [compl_compl]) d r]
  constructor
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩) <;> exact ⟨_,rfl⟩
  rintro ⟨t,rfl⟩
  rcases all_lifts h zero g a t with ⟨u,rfl⟩|⟨v,rfl⟩
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

end Titanic

end Rankwidth
end
