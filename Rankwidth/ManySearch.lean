module

public import Rankwidth.Rebuild

/-! The many-child search, starting at real child tables and ending
at a numbered copy with the prescribed parent words. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C S U : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Graph V C} {H : Graph W C} {X : Finset V} {Y : Finset W}
variable [DecidableEq D] {c : V → D} {q n : D → ℕ}

namespace Children
open Probe Roles
variable (A : Children G X c q n) (s : V → S)
  (encode : ∀ z, Item C S z ↪ U)

variable [LinearOrder U] [Nonempty U] {b N : ℕ} (order : Offer b ↪ ℕ)

def Result (out : Entry (Fin N) C S) :=
  ∃ (ds : Enumeration D)
    (t : Chart (rectangle G.edge X X) (fun x : ↥X => c x) (Offer.Types b))
    (o : Offer b) (l : List U),
    Offer.Winner ds (A.options s encode) t order o l ∧
      Rebuild (encode (6*o.d)) (o.layout.decode o.table) l out

theorem result_exists [Fintype D]
    (h : BoundedUnions (rectangle G.edge X X) (fun x : ↥X => c x) b)
    (parent : PortNames G X s) (size : X.card = N) :
    ∃ out : Entry (Fin N) C S, A.Result s encode order out ∧ Displays G X s out := by
  classical
  subst N
  let ds : Enumeration D := ⟨univ.toList,nodup_toList _,fun _ => mem_toList.mpr (mem_univ _)⟩
  let M := rectangle G.edge X X
  have sym : ∀ i j, M i j = M j i := fun i j => G.sym i j
  obtain ⟨t⟩ := chart_exists sym h
  have live := A.available s encode parent
  obtain ⟨o,l,win⟩ := Offer.winner_exists ds _ t order sym h live
  obtain ⟨best,_,⟨f,v,g,ex,pos,eq,choices,sorted⟩,_⟩ :=
    (Offer.winner_iff ds _ t order live o l).mp win
  let link := o.layout.decode o.table
  let r := reports G c v
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ X) (ne : c x ≠ c y) :
      link (r x) (r y) = G.edge x y :=
    best.read sym h ex pos eq (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) ne
  have copies (i) : ∃ w : Item C S (6*o.d), encode _ w = g i ∧
      Displays G (child X c i) (fun x => (s x,r x)) w.2 := by
    obtain ⟨u,e,m⟩ := A.options_sound s encode v (choices i)
    exact ⟨⟨n i,u⟩,e,m⟩
  obtain ⟨out,joined,display⟩ := rebuild_exists ds copies cross
  rw [sorted] at joined
  exact ⟨out,⟨ds,t,o,l,win,joined⟩,display⟩

variable [DecidableEq E] {d : W → E} {k m : E → ℕ}
  (B : Children H Y d k m) (t : W → S) {e : V ≃ W} {a : D ≃ E}

theorem result_eq (g : Agree e a A B) (words : ∀ x ∈ X, s x = t (e x))
    (left : PortNames G X s) (right : PortNames H Y t)
    {out out' : Entry (Fin N) C S} (p : A.Result s encode order out)
    (p' : B.Result t encode order out') : out = out' := by
  obtain ⟨ds,T,o,l,win,r⟩ := p
  obtain ⟨es,T',o',l',win',r'⟩ := p'
  have matchT := A.options_map s encode B t g words
  have w := (Offer.winner_map ds _ T order es _ T' (A.available s encode left)
    (B.available t encode right) matchT o l).mp win
  obtain ⟨rfl,rfl⟩ := Offer.winner_unique es _ T' order w win'
  exact r.unique r'

end Children
end Rankwidth
end
