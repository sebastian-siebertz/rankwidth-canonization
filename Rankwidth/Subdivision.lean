module

public import Rankwidth.SuitableStep

/-! No choice of a particular vertex ordering enters the partition.
The common blocks are proper and can be evaluated once for every
order of the sweep. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D E V W C : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
  {G : Graph V C} {H : Graph W C} {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}
  {X : Finset D} {k j : ℕ}

omit [DecidableEq D] [Fintype D] [Fintype E] in
theorem mapTests_card (p : D ≃ E) (F : Finset (Finset D)) : (mapTests p F).card = F.card :=
  card_image_of_injective _ (fun _ _ h => map_injective _ h)

theorem choice_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i)) (X : Finset D) :
    (useCover H b (X.map p.toEmbedding) ↔ useCover G a X) ∧
    testOrders H b (X.map p.toEmbedding) =
      (testOrders G a X).image (fun L => L.map (fun S => S.map p.toEmbedding)) := by
  have rank : ∀ S, (cutRank H.edge ∘ expand b) (S.map p.toEmbedding) =
      (cutRank G.edge ∘ expand a) S := atom_rank e p iso.edge atms
  have flats := flat_transport e p iso.edge atms X
  have sides := largest_transport p rank X
  constructor
  · rw [useCover,useCover,flats,sides,mapTests_card]
    simp [mapTests]
  · rw [testOrders,testOrders,flats,sides,atom_rank e p iso.edge atms]
    have ne (F : Finset (Finset D)) : (mapTests p F).Nonempty ↔ F.Nonempty := image_nonempty
    simp only [ne]
    split
    · exact flatOrders_map iso atms _
    · exact allOrders_map _ _

theorem cells_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i))
    (X : Finset D) (k : ℕ) (x : D) :
    subdivision H b (X.map p.toEmbedding) k (testOrders H b (X.map p.toEmbedding)) (p x) =
    (subdivision G a X k (testOrders G a X) x).map p.toEmbedding := by
  rw [(choice_map iso atms X).2]
  exact subdivision_map iso atms X k _ x

variable {f : Finset D → ℕ} {T : Terminal f k j} {part : D → Finset D}

theorem ValidCells.partition {b : ℕ} (cells : ValidCells T X part b) (ne : X.Nonempty) :
    let F := X.image part
    F.biUnion id = X ∧ (F : Set (Finset D)).PairwiseDisjoint id ∧ 2 ≤ F.card ∧
      ∀ A ∈ F, A.Nonempty ∧ A ⊂ X ∧ T.Suitable A ∧ f A ≤ b := by
  intro F
  have proper (A) (m : A ∈ F) : A.Nonempty ∧ A ⊂ X ∧ T.Suitable A ∧ f A ≤ b := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨self,sub,good,low,_⟩ := cells.valid x hx
    exact ⟨⟨x,self⟩,sub,good,low⟩
  have cover : F.biUnion id = X := by
    ext x
    constructor
    · intro m
      obtain ⟨A,a,m⟩ := mem_biUnion.mp m
      exact (proper A a).2.1.1 m
    · intro m
      exact mem_biUnion.mpr ⟨part x,mem_image_of_mem _ m,(cells.valid x m).1⟩
  refine ⟨cover,?_,?_,proper⟩
  · intro A a B b diff
    obtain ⟨x,m,rfl⟩ := mem_image.mp a
    obtain ⟨y,n,rfl⟩ := mem_image.mp b
    exact disjoint_left.mpr fun z u v => diff
      (((cells.valid x m).2.2.2.2 z u).symm.trans ((cells.valid y n).2.2.2.2 z v))
  · have live : F.Nonempty := ne.image _
    have := card_pos.mpr live
    by_contra! h
    obtain ⟨A,eq⟩ := card_eq_one.mp (show F.card = 1 by omega)
    have mem : A ∈ F := by rw [eq]; simp
    rw [eq,show ({A} : Finset (Finset D)).biUnion id = A by ext; simp] at cover
    exact (proper A mem).2.1.2 cover.ge

end Rankwidth
end
