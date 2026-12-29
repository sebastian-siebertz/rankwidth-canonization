module

public import Rankwidth.Trials

/-! All admissible choices move in both directions. The original
tree and the particular witnesses used to prove existence are absent
from the definition of the alternatives. -/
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

theorem group_slice {I J : Type} [DecidableEq I] [DecidableEq J] {c : D → I} {d : E → J}
    (v : I ≃ J) (change : ∀ x, d (p x) = v (c x)) (Y : Finset D) (i : I) :
    Y.map p.toEmbedding ∩ expand d {v i} = (Y ∩ expand c {i}).map p.toEmbedding := by
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  simp [mem_expand,change]

theorem pass_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (small : ∀ U, R.small (U.map p.toEmbedding) ↔ T.small U)
    (sm : ∀ U, s.small (U.map p.toEmbedding) ↔ t.small U)
    (wt : ∀ x, u (p x) = w x) {z : Pair D} {v : Last D V}
    (ok : Pass F T t X Y w z v) :
    Pass F R s (X.map p.toEmbedding) (Y.map p.toEmbedding) u (pairs p z)
      ((p.finsetCongr.sumCongr e.finsetCongr) v) := by
  have rank := atom_rank e p iso.edge atoms
  cases v with
  | inl U =>
    rw [Pass] at ok
    change Pass _ _ _ _ _ _ _ (.inl (U.map p.toEmbedding))
    rw [Pass,← map_inter,← map_sdiff]
    exact ⟨cut_map iso atoms sm wt ok.1,ok.2.1.move rank small,ok.2.2.move rank small⟩
  | inr B =>
    simp only [Pass] at ok
    change Pass _ _ _ _ _ _ _ (.inr (B.map e.toEmbedding))
    simp only [Pass,card_map]
    have change := color_map F iso atoms wt Y B
    refine ⟨ok.1,Bank.can_map iso atoms _ change ok.2.1,?_⟩
    intro i m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    simp only [Equiv.toEmbedding_apply,change]
    rw [group_slice _ change]
    exact (ok.2.2 _ (mem_image_of_mem _ hx)).move rank small

theorem valid_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (small : ∀ U, R.small (U.map p.toEmbedding) ↔ T.small U)
    (sm : ∀ U, s.small (U.map p.toEmbedding) ↔ t.small U)
    (wt : ∀ x, u (p x) = w x) {v : Data D V} (ok : Valid F T t X w v) :
    Valid F R s (X.map p.toEmbedding) u (move p e v) := by
  have rank := atom_rank e p iso.edge atoms
  obtain ⟨o,l,r,g⟩ := ok
  have scale : ∀ x, scaled k j u (p x) = scaled k j w x := fun x => by simp [scaled,rescale,wt]
  refine ⟨?_,?_,?_,?_⟩
  · rw [total_map p wt,winners_map p rank sm scale]
    exact mem_map_of_mem _ o
  · change Ready R (X.map p.toEmbedding ∩ v.1.1.map p.toEmbedding)
    rw [← map_inter]
    exact l.move rank small
  · change Ready R ((X.map p.toEmbedding \ v.1.1.map p.toEmbedding) ∩ v.1.2.map p.toEmbedding)
    rw [← map_sdiff,← map_inter]
    exact r.move rank small
  · rw [show (move p e v).1 = pairs p v.1 from rfl,cover_map,← map_sdiff]
    exact pass_map F iso atoms small sm wt g

theorem valid_iff (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (small : ∀ U, R.small (U.map p.toEmbedding) ↔ T.small U)
    (sm : ∀ U, s.small (U.map p.toEmbedding) ↔ t.small U)
    (wt : ∀ x, u (p x) = w x) (v : Data D V) :
    Valid F R s (X.map p.toEmbedding) u (move p e v) ↔ Valid F T t X w v := by
  refine ⟨fun h => ?_,valid_map F iso atoms small sm wt⟩
  have inv (i) : a (e.symm i) = p.symm (b i) := by
    apply p.injective
    rw [← atoms,e.apply_symm_apply,p.apply_symm_apply]
  have rev (U : Finset E) : T.small (U.map p.symm.toEmbedding) ↔ R.small U := by
    rw [← small,map_back]
  have rev' (U : Finset E) : t.small (U.map p.symm.toEmbedding) ↔ s.small U := by
    rw [← sm,map_back]
  have wt' (y) : w (p.symm y) = u y := by simpa using (wt (p.symm y)).symm
  have q := valid_map F iso.symm inv rev rev' wt' h
  have back (y : Finset D) : (y.map p.toEmbedding).map p.symm.toEmbedding = y :=
    map_back p.symm y
  have back' (y : Finset V) : (y.map e.toEmbedding).map e.symm.toEmbedding = y :=
    map_back e.symm y
  have eq : move p.symm e.symm (move p e v) = v := by
    rcases v with ⟨⟨a,b⟩,l|r⟩ <;> simp [move,pairs,back,back']
  rw [back,eq] at q
  exact q

end Trial
end Rankwidth
end
