module

public import Rankwidth.ChildrenMap

/-! Restore the ordered blocks from the sorted sequence, even if several
blocks have equal codes. The numbering uses consecutive intervals. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C S U : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Graph V C} {H : Graph W C} {X : Finset V} {Y : Finset W} {n q : ℕ}

open Roles

theorem Enumeration.order [LinearOrder U] (ds : Enumeration D) (g : D → U) :
    ∃ (m : ℕ) (e : Fin m ≃ D), List.ofFn (g ∘ e) = sorted ds.seq g := by
  let L := ds.seq.insertionSort fun x y => g x ≤ g y
  have pm : L.Perm ds.seq := List.perm_insertionSort ..
  have inj := List.nodup_iff_injective_get.mp (pm.symm.nodup ds.once)
  have onto : Function.Surjective L.get :=
    fun d => List.get_of_mem (pm.mem_iff.mpr (ds.total d))
  refine ⟨L.length,Equiv.ofBijective L.get ⟨inj,onto⟩,?_⟩
  change List.ofFn (g ∘ L.get) = _
  rw [← List.map_ofFn,List.ofFn_get]
  exact List.map_insertionSort _ _ _ _ (fun _ _ _ _ => Iff.rfl)

omit [DecidableEq V] [Fintype V] in
theorem Displays.size {I : Type} [Fintype I] {s : V → S} {out : Entry I C S}
    (h : Displays G X s out) : Fintype.card I = X.card := by
  obtain ⟨e,inj,onto,_⟩ := h
  let f : I → ↥X := fun i => ⟨e i,(onto _).mpr ⟨i,rfl⟩⟩
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨i,hx⟩ := (onto _).mp x.property
    exact ⟨i,Subtype.ext hx⟩
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.ofBijective f ⟨fun _ _ h => inj (congrArg Subtype.val h),sur⟩)

variable {z : ℕ} {encode : Item C S z ↪ U}
  {link : (Fin z → Option Bit) → (Fin z → Option Bit) → Bit}

def Rebuild (encode : Item C S z ↪ U)
    (link : (Fin z → Option Bit) → (Fin z → Option Bit) → Bit)
    (codes : List U) (out : Entry (Fin n) C S) :=
  ∃ (m : ℕ) (w : Fin m → Item C S z)
    (K : Entry ((i : Fin m) × Fin (w i).1) C S) (len : ∑ i, (w i).1 = n),
    List.ofFn (encode ∘ w) = codes ∧ Assembled (fun i => (w i).2) link K ∧
      K.number (finSigmaFinEquiv.trans (finCongr len)) = out

theorem Rebuild.unique {l : List U} {x y : Entry (Fin n) C S}
    (a : Rebuild encode link l x) (b : Rebuild encode link l y) : x = y := by
  obtain ⟨m,w,K,h,rfl,k,rfl⟩ := a
  obtain ⟨u,v,J,h',eq,j,rfl⟩ := b
  have len : u = m := by simpa using congrArg List.length eq
  subst u
  have same : v = w := funext fun i => encode.injective (congrFun (List.ofFn_injective eq) i)
  subst v
  rw [k.unique j]

omit [DecidableEq V] [Fintype V] in
theorem rebuild_exists [LinearOrder U] [DecidableEq D] {c : V → D}
    {s : V → S} {r : V → Fin z → Option Bit} {g : D → U} (ds : Enumeration D)
    (copies : ∀ i, ∃ w : Item C S z, encode w = g i ∧
      Displays G (child X c i) (fun x => (s x,r x)) w.2)
    (cross : ∀ x ∈ X, ∀ y ∈ X, c x ≠ c y → link (r x) (r y) = G.edge x y) :
    ∃ out : Entry (Fin X.card) C S, Rebuild encode link (sorted ds.seq g) out ∧ Displays G X s out := by
  classical
  choose items code sound using copies
  obtain ⟨m,e,eq⟩ := Enumeration.order ds g
  let w := items ∘ e
  let d := e.symm ∘ c
  have same (i : Fin m) : child X d i = child X c (e i) := by
    ext x
    simp [child,d,e.symm_apply_eq]
  have ok (i) : Displays G (child X d i) (fun x => (s x,r x)) (w i).2 := by
    rw [same]
    exact sound _
  obtain ⟨K,a,b⟩ := assemble (link := link) ok
    (fun x hx y hy n => cross x hx y hy (fun h => n (congrArg e.symm h)))
  have len : ∑ i, (w i).1 = X.card := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using b.size
  refine ⟨_,⟨m,w,K,len,?_,a,rfl⟩,b.number _⟩
  rw [← eq,show encode ∘ w = g ∘ e from funext fun i => code (e i)]

end Rankwidth
end
