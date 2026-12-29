module

public import Rankwidth.Functionals

/-! All orders supplied by port bases. Different bases may lead to
the same list. Multiplicities are irrelevant for common refinement. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {e : V ≃ W} {p : D ≃ E} {a : V → D} {b : W → E}
  {X : Finset D} {Y : Finset E} {q : ℕ}

theorem kernel_map (_iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i))
    {i : Index G (expand a X) q} {j : Index H (expand b (X.map p.toEmbedding)) q}
    (names : Across e i j) (u : Fin q → Bit) :
    kernelTest b (X.map p.toEmbedding) j.basisOf.word u =
      (kernelTest a X i.basisOf.word u).map p.toEmbedding := by
  classical
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  simp only [kernelTest,mem_filter,mem_map_equiv,Equiv.symm_apply_apply]
  apply and_congr_right
  intro m
  constructor
  · intro test z eq
    have mem : z ∈ expand a X := mem_expand.mpr (by rwa [eq])
    simpa only [names z mem] using test (e z) (by rw [atms,eq])
  · intro test z eq
    obtain ⟨v,rfl⟩ := e.surjective z
    have same := p.injective ((atms v).symm.trans eq)
    rw [names v (mem_expand.mpr (by rwa [same]))]
    exact test v same

variable [Fintype D] [Fintype E]

theorem flatSide_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i))
    {i : Index G (expand a X) q} {j : Index H (expand b (X.map p.toEmbedding)) q}
    (names : Across e i j) (u : Fin q → Bit) :
    flatSide j u = (flatSide i u).map p.toEmbedding := by
  have rank := atom_rank e p iso.edge atms
  have val (S : Finset D) : reward (fun S => cutRank H.edge (expand b S)) (X.map p.toEmbedding)
      (S.map p.toEmbedding) = reward (fun S => cutRank G.edge (expand a S)) X S := by
    simp only [reward,rank,card_map]
  have best : Best (cutRank G.edge ∘ expand a) X (kernelTest a X i.basisOf.word u) (flatSide i u) :=
    (best_exists ((cutRank_connectivity G.edge G.sym).contract a) _ _).choose_spec.1
  apply Eq.symm
  apply (best_exists ((cutRank_connectivity H.edge H.sym).contract b)
    (X.map p.toEmbedding) (kernelTest b _ j.basisOf.word u)).choose_spec.2
  rw [kernel_map iso atms names]
  refine ⟨map_subset_map.mpr best.inside,?_,?_⟩
  · intro Z h
    rw [← map_back p Z] at h ⊢
    rw [val,val]
    exact best.top _ (map_subset_map.mp h)
  · intro Z h le
    rw [← map_back p Z] at h le ⊢
    rw [val,val] at le
    exact map_subset_map.mpr (best.largest _ (map_subset_map.mp h) le)

theorem flatOrder_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i))
    {i : Index G (expand a X) q} {j : Index H (expand b (X.map p.toEmbedding)) q}
    (names : Across e i j) :
    flatOrder j = (flatOrder i).map (fun S => S.map p.toEmbedding) := by
  have eq : flatSide j = (fun S => S.map p.toEmbedding) ∘ flatSide i :=
    funext (flatSide_map iso atms names)
  have filter (L : List (Finset D)) :
      (L.map (fun S => S.map p.toEmbedding)).filter (fun S => decide S.Nonempty) =
      (L.filter (fun S => decide S.Nonempty)).map (fun S => S.map p.toEmbedding) := by
    rw [List.filter_map]
    simp [Function.comp_def]
  rw [flatOrder,flatOrder,eq,← List.map_map,filter]

def flatOrders (G : Graph V C) (a : V → D) (X : Finset D) (q : ℕ) :
    Finset (List (Finset D)) := by
  classical
  exact univ.image (fun i : Index G (expand a X) q => flatOrder i)

theorem mem_flatOrders (L : List (Finset D)) :
    L ∈ flatOrders G a X q ↔ ∃ i : Index G (expand a X) q, flatOrder i = L := by
  classical
  simp [flatOrders]

theorem flatOrders_bound (rank : cutRank G.edge (expand a X) = q) :
    (flatOrders G a X q).card ≤ 2^(q^2) := by
  classical
  subst q
  unfold flatOrders
  apply card_image_le.trans
  rw [card_univ,← Nat.card_eq_fintype_card]
  exact index_bound _ _

theorem flatOrders_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i)) (q : ℕ) :
    flatOrders H b (X.map p.toEmbedding) q =
      (flatOrders G a X q).image (fun L => L.map (fun S => S.map p.toEmbedding)) := by
  have sets (x) : x ∈ expand a X ↔ e x ∈ expand b (X.map p.toEmbedding) := by
    simp [mem_expand,atms]
  ext L
  constructor
  · intro m
    obtain ⟨j,rfl⟩ := (mem_flatOrders L).mp m
    obtain ⟨i,n⟩ := across_exists iso.symm (U := expand a X) (by intro y; simp [sets]) j
    have same : Across e i j := n.reverse (by intro y; simp [sets])
    exact mem_image.mpr ⟨_,(mem_flatOrders _).mpr ⟨i,rfl⟩,(flatOrder_map iso atms same).symm⟩
  · intro m
    obtain ⟨K,k,rfl⟩ := mem_image.mp m
    obtain ⟨i,rfl⟩ := (mem_flatOrders K).mp k
    obtain ⟨j,n⟩ := across_exists iso sets i
    exact (mem_flatOrders _).mpr ⟨j,flatOrder_map iso atms n⟩

end Rankwidth
end
