module

public import Rankwidth.ManySearch

/-! The many-child analogue of the binary table constructor. An entry
is made for each parent index. The child tables are shared by all
indices and by all the layouts examined in a search. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C S U : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Graph V C} {H : Graph W C} {X : Finset V} {Y : Finset W} {n q : ℕ}

open Probe

def blankCode : Option Bit → ℕ
  | none => 0
  | some b => b.val + 1

theorem blankCode_injective : Function.Injective blankCode := by
  rintro (_|x) (_|y) eq <;> simp [blankCode] at eq ⊢
  exact ZMod.val_injective 2 eq

def blockCode (enc : C ↪ ℕ) (q z : ℕ) (u : Item C (Fin q → Bit) z) :=
  [u.1] :: (key enc u.2.graph ++ List.ofFn fun i =>
    (List.ofFn fun j => ((u.2.name i).1 j).val) ++
    List.ofFn fun j => blankCode ((u.2.name i).2 j))

def blockEmbedding (enc : C ↪ ℕ) (q z : ℕ) : Item C (Fin q → Bit) z ↪ List (List ℕ) where
  toFun := blockCode enc q z
  inj' := by
    rintro ⟨n,⟨G,p⟩⟩ ⟨m,⟨H,r⟩⟩ eq
    simp only [blockCode,List.cons.injEq] at eq
    obtain ⟨e,eq⟩ := eq
    have same : n = m := by simpa using e
    subst m
    obtain ⟨a,b⟩ := List.append_inj eq (by simp [key])
    have graphs := key_injective enc a
    have words : p = r := by
      funext i
      obtain ⟨h,k⟩ := List.append_inj (congrFun (List.ofFn_injective b) i) (by simp)
      exact Prod.ext (funext fun j => ZMod.val_injective 2 (congrFun (List.ofFn_injective h) j))
        (funext fun j => blankCode_injective (congrFun (List.ofFn_injective k) j))
    subst H r
    rfl

def offerOrder (b : ℕ) : Offer b ↪ ℕ :=
  (Fintype.equivFin (Offer b)).toEmbedding.trans ⟨Fin.val,fun _ _ h => Fin.ext h⟩

namespace Children
variable [DecidableEq D] [Fintype D] {c : V → D} {Q N : D → ℕ} {b : ℕ}
  (A : Children G X c Q N) (enc : C ↪ ℕ)
  (h : BoundedUnions (rectangle G.edge X X) (fun x : ↥X => c x) b)
  (size : X.card = n)

include h size in
def many (q : ℕ) : Table G X q n where
  entry i := (A.result_exists i.basisOf.word (blockEmbedding enc q) (offerOrder b)
    h i.basisOf.names size).choose
  sound i := (A.result_exists i.basisOf.word (blockEmbedding enc q) (offerOrder b)
    h i.basisOf.names size).choose_spec.2

theorem many_spec (i : Index G X q) :
    A.Result i.basisOf.word (blockEmbedding enc q) (offerOrder b) ((A.many enc h size q).entry i) :=
  (A.result_exists i.basisOf.word (blockEmbedding enc q) (offerOrder b)
    h i.basisOf.names size).choose_spec.1

variable [DecidableEq E] [Fintype E] {d : W → E} {K L : E → ℕ}
  (B : Children H Y d K L) {e : V ≃ W} {a : D ≃ E}

theorem many_map (g : Agree e a A B)
    (bound : BoundedUnions (rectangle H.edge Y Y) (fun x : ↥Y => d x) b)
    (sy : Y.card = n) (q : ℕ) :
    Matches e (A.many enc h size q) (B.many enc bound sy q) := by
  intro i j names
  exact A.result_eq i.basisOf.word (blockEmbedding enc q) (offerOrder b) B j.basisOf.word
    g (fun x hx => (names x hx).symm) i.basisOf.names j.basisOf.names
    (A.many_spec enc h size i) (B.many_spec enc bound sy j)

end Children
end Rankwidth
end
