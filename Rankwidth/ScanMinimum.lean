module

public import Rankwidth.Compressed

/-! The scan can forget the types after the local options have been
formed. For fixed roles and common table, the least sorted sequence
depends only on the underlying vertex choices and child copies. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Roles Finset
variable {V D R T Z A W E : Type} [DecidableEq D] [DecidableEq R]
  [DecidableEq E] [LinearOrder A] {M : Matrix V V Bit} {c : V → D}
  {N : Matrix W W Bit} {d : W → E}

omit [DecidableEq D] [DecidableEq E] in
theorem Roles.sorted_map (ds : Enumeration D) (es : Enumeration E) (a : D ≃ E)
    (g : D → A) : sorted ds.seq g = sorted es.seq (g ∘ a.symm) := by
  have eq : ds.seq.Perm (es.seq.map a.symm) := by
    apply (List.perm_ext_iff_of_nodup ds.once (es.once.map a.symm.injective)).mpr
    intro i
    exact iff_of_true (ds.total i) (List.mem_map.mpr ⟨a i,es.total _,a.symm_apply_apply _⟩)
  have p := eq.map g
  rw [List.map_map] at p
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..)
  exact (List.perm_insertionSort _ _).trans (p.trans (List.perm_insertionSort _ _).symm)

namespace Probe
variable (ds : Enumeration D) (make : Make c R Z A) (role : Z → R) (t : Chart M c T)
  (C : Matrix Z Z Bit) (s : List A) [Fintype R] [Nonempty A]

def reached (s : List A) := ∃ w, compressed role t w = C ∧ found ds (choices make role t w) s

def least (P : List A → Prop) (s : List A) := P s ∧ ∀ u, P u → s ≤ u

theorem reached_sound (h : reached ds make role t C s) : actual ds make role M C s := by
  obtain ⟨w,e,m⟩ := h
  exact (compression_iff ds make role t C s).mpr ⟨w,e,((found_iff ..).mp m).1⟩

theorem reached_le (h : actual ds make role M C s) :
    ∃ u, reached ds make role t C u ∧ u ≤ s := by
  obtain ⟨w,e,m⟩ := (compression_iff ds make role t C s).mp h
  obtain ⟨⟨r,u⟩,h,eq,l⟩ := (scan_correct _).2 _
    ((all_iff ds (choices make role t w) s).mpr m)
  change r = univ at eq
  subst r
  exact ⟨u,⟨w,e,h⟩,l⟩

theorem scan_minimum :
    least (reached ds make role t C) s ↔ least (actual ds make role M C) s := by
  constructor
  · rintro ⟨m,best⟩
    refine ⟨reached_sound ds make role t C s m,fun u h => ?_⟩
    obtain ⟨v,a,b⟩ := reached_le ds make role t C u h
    exact (best _ a).trans b
  · rintro ⟨m,best⟩
    have le (u) (h : reached ds make role t C u) :=
      best u (reached_sound ds make role t C u h)
    obtain ⟨v,a,b⟩ := reached_le ds make role t C s m
    exact ⟨le_antisymm b (le _ a) ▸ a,le⟩

omit [DecidableEq R] [Fintype R] [Nonempty A] in
theorem actual_map (es : Enumeration E) (build : Make d R Z A)
    (e : V ≃ W) (a : D ≃ E) (child : ∀ x, d (e x) = a (c x))
    (edge : ∀ x y, M x y = N (e x) (e y))
    (copies : ∀ i r (l : {x // c x = i} → Z → Option Bit)
      (u : {x // d x = a i} → Z → Option Bit),
      (∀ x, l x = u ⟨e x,by rw [child,x.property]⟩) → make i r l = build (a i) r u)
    (h : actual ds make role M C s) : actual es build role N C s := by
  obtain ⟨f,v,g,hf,pos,rfl,m,rfl⟩ := h
  have same (x) : mask M c v x = mask N d (e ∘ v) (e x) := by
    funext j
    simp [mask,child,edge]
  refine ⟨f ∘ a.symm,e ∘ v,g ∘ a.symm,?_,?_,?_,?_,(sorted_map ds es a g).symm⟩
  · intro r
    obtain ⟨i,p,q⟩ := hf r
    refine ⟨a i,by simpa using p,fun j hj => ?_⟩
    exact (a.apply_symm_apply j).symm.trans (congrArg a (q _ hj))
  · intro i
    simp [child,pos]
  · ext i j
    exact congrArg (fun u : Z → Option Bit => (u j).getD 0) (same (v i)).symm
  · intro j
    obtain ⟨i,rfl⟩ := a.surjective j
    simp only [Function.comp_apply,a.symm_apply_apply]
    rw [← copies i (f i) (fun x => mask M c v x.val) _ (fun x => same x)]
    exact m i

end Probe
end Rankwidth
end
