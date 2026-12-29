module

public import Rankwidth.TerminalMap

/-! Terminal alternatives. Keep a winning pair and then either
one more small side, one heavy atom, one metric ball, or a split
obtained from a span of at most 2k rows. -/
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
  {R : Terminal (cutRank H.edge ∘ expand b) k (j+1)} {w : D → ℕ} {u : E → ℕ}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {s : Tangle (cutRank H.edge ∘ expand b) j}

abbrev Last (D V : Type) := Finset D ⊕ Finset V
abbrev Data (D V : Type) := Pair D × Last D V

def scaled (k j : ℕ) (w : D → ℕ) := rescale (4^(j+1)) ((limit k)^5) k w

def coloring (G : Graph V C) (a : V → D) (Y : Finset D) (w : D → ℕ) (B : Finset V) :=
  shade G.edge (F.onAtoms G.edge a (sample G.edge a Y w k)) a B

def Cut (t : Tangle (cutRank G.edge ∘ expand a) j) (k : ℕ) (X Y : Finset D)
    (w : D → ℕ) (z : Pair D) (U : Finset D) :=
  Optimal t X (scaled k j w) (total X w) (covered z) U ∨
    (∃ x ∈ Y, U = {x}) ∨
    ∃ x y, let L := sample G.edge a Y w k
           U = ball L x (distance L x y)

def Pass (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j)
    (X Y : Finset D) (w : D → ℕ) (z : Pair D) : Last D V → Prop
  | .inl U => Cut t k X Y w z U ∧ Ready T (Y ∩ U) ∧ Ready T (Y \ U)
  | .inr B =>
      let c := coloring F G a Y w B
      B.card ≤ 2*k ∧ Bank.CanJoin G a Y c (2*k) ∧
        ∀ i ∈ Y.image c, Ready T (Y ∩ expand c {i})

def Valid (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j)
    (X : Finset D) (w : D → ℕ) (v : Data D V) :=
  v.1 ∈ winners t X (scaled k j w) (total X w) ∧
    Ready T (X ∩ v.1.1) ∧ Ready T ((X \ v.1.1) ∩ v.1.2) ∧
    Pass F T t X (X \ covered v.1) w v.1 v.2

def move (p : D ≃ E) (e : V ≃ V) : Data D V ≃ Data E V :=
  (pairs p).prodCongr (p.finsetCongr.sumCongr e.finsetCongr)

theorem color_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (wt : ∀ x, u (p x) = w x) (Y : Finset D) (B : Finset V) (x : D) :
    coloring F H b (Y.map p.toEmbedding) u (B.map e.toEmbedding) (p x) =
      p.finsetCongr.optionCongr (coloring F G a Y w B x) :=
  shade_map iso.edge atoms (F.onAtoms_map iso.edge atoms (sample_map iso.edge atoms wt Y k)) B x

theorem cut_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (sm : ∀ U, s.small (U.map p.toEmbedding) ↔ t.small U)
    (wt : ∀ x, u (p x) = w x) {z : Pair D} {U : Finset D} (ok : Cut t k X Y w z U) :
    Cut s k (X.map p.toEmbedding) (Y.map p.toEmbedding) u (pairs p z) (U.map p.toEmbedding) := by
  rcases ok with opt | ⟨x,m,rfl⟩ | ⟨x,y,h⟩
  · left
    rw [total_map p wt,cover_map]
    exact opt.move (atom_rank e p iso.edge atoms) sm (fun x => by simp [scaled,rescale,wt])
  · exact .inr (.inl ⟨p x,by simpa using m,by simp⟩)
  · have eq := sample_map iso.edge atoms wt Y k
    refine .inr (.inr ⟨p x,p y,?_⟩)
    dsimp only at h ⊢
    rw [distance_map eq,ball_map eq,h]

end Trial
end Rankwidth
end
