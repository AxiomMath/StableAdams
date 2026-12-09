module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.DimensionFiltration
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.Cofibration.Pushout
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One step of the latching filtration is a closed-HEP pushout

For a simplicial CGWH space `Y` and `d < n`, with `E = {e : [n] ↠ [d]}` (finite, discrete):

`filt (d+1) ≅ filt d ⊔_{E × L_d Y} (E × Y_d)` (`filtHomeo`), the attaching map being
`(e, y) ↦ Y(e) y`. The proof uses the Eilenberg–Zilber uniqueness: a point of
`filt (d+1) \ filt d` is `Y(e) w` for a *unique* epi `e` and nondegenerate `w`, and `Y(e) w ∈ filt d`
iff `w ∈ L_d Y`. The inverse is continuous by finite closed pasting over `filt d` and the closed
images `Y(e)(Y_d)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval
open StableAdams.ArithmeticFractureSquare.NDR Set

universe u

namespace StableAdams.SimplicialSpaceRealization

instance (n d : ℕ) : TopologicalSpace (EpiTo n d) := ⊥
instance (n d : ℕ) : DiscreteTopology (EpiTo n d) := ⟨rfl⟩

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {n d : ℕ}

/-- The latching part `E × L_d Y ⊂ E × Y_d`. -/
def latchPart (n d : ℕ) (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :
    Set (EpiTo n d × Y.obj (op (SimplexCategory.mk d))) := univ ×ˢ degenUnion Y d

theorem ndim_lt_of_degen (e : EpiTo n d) {y : Y.obj (op (SimplexCategory.mk d))}
    (hy : y ∈ degenUnion Y d) : ndim Y (Y.map e.1.op y) < d := by
  obtain ⟨α, y', rfl⟩ := Set.mem_iUnion.1 hy
  haveI := e.2
  haveI := α.epi
  have : Y.map e.1.op (Y.map α.hom.op y') = Y.map (e.1 ≫ α.hom).op y' := by
    rw [op_comp, Y.map_comp]; rfl
  rw [this]
  exact lt_of_le_of_lt (ndim_le_of Y (e.1 ≫ α.hom) y') α.lt

/-- The attaching map `(e, y) ↦ Y(e) y`. -/
def latchAtt (n d : ℕ) (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : C(latchPart n d Y, filt Y n d) :=
  ⟨fun p => ⟨Y.map p.1.1.1.op p.1.2, ndim_lt_of_degen p.1.1 p.2.2⟩, by
    have hF : Continuous fun q : EpiTo n d × Y.obj (op (SimplexCategory.mk d)) => Y.map q.1.1.op q.2 :=
      continuous_prod_of_discrete_left.2 fun e => (Y.map e.1.op).hom.continuous
    exact Continuous.subtype_mk (hF.comp continuous_subtype_val) _⟩

/-- A point `Y(e) w` with `w` nondegenerate has nondegenerate dimension `d`. -/
theorem ndim_of_nondeg (e : EpiTo n d) {w : Y.obj (op (SimplexCategory.mk d))}
    (hw : w ∉ degenUnion Y d) : ndim Y (Y.map e.1.op w) = d := by
  have hwnd : w ∈ (uZ Y).nonDegenerate d := by
    intro hdeg
    apply hw
    rw [SSet.mem_degenerate_iff] at hdeg
    obtain ⟨m, hm, g, hg, z, rfl⟩ := hdeg
    exact Set.mem_iUnion.2 ⟨⟨m, hm, g, hg⟩, z, rfl⟩
  haveI := e.2
  exact ndim_eq Y _ e.1 ⟨w, hwnd⟩ rfl

theorem mem_degen_of_filt (e : EpiTo n d) {w : Y.obj (op (SimplexCategory.mk d))}
    (h : Y.map e.1.op w ∈ filt Y n d) : w ∈ degenUnion Y d := by
  by_contra hw
  have := ndim_of_nondeg e hw
  change ndim Y _ < d at h
  omega

/-- **Eilenberg–Zilber uniqueness at the top of the filtration.** -/
theorem eq_of_top {e e' : EpiTo n d} {w w' : Y.obj (op (SimplexCategory.mk d))}
    (hw : w ∉ degenUnion Y d) (h : Y.map e.1.op w = Y.map e'.1.op w') : e = e' ∧ w = w' := by
  have hw' : w' ∉ degenUnion Y d := by
    intro hw'
    have h1 := ndim_of_nondeg e hw
    rw [h] at h1
    have := ndim_lt_of_degen e' hw'
    omega
  have hnd : ∀ {v}, v ∉ degenUnion Y d → v ∈ (uZ Y).nonDegenerate d := by
    intro v hv hdeg
    apply hv
    rw [SSet.mem_degenerate_iff] at hdeg
    obtain ⟨m, hm, g, hg, z, rfl⟩ := hdeg
    exact Set.mem_iUnion.2 ⟨⟨m, hm, g, hg⟩, z, rfl⟩
  haveI := e.2
  haveI := e'.2
  have h1 := (uZ Y).unique_nonDegenerate_simplex (Y.map e.1.op w) e.1 ⟨w, hnd hw⟩ rfl e'.1
    ⟨w', hnd hw'⟩ h
  have h2 := (uZ Y).unique_nonDegenerate_map (Y.map e.1.op w) e.1 ⟨w, hnd hw⟩ rfl e'.1
    ⟨w', hnd hw'⟩ h
  exact ⟨Subtype.ext h2, congrArg Subtype.val h1⟩


theorem exists_top (z : filt Y n (d + 1)) (hz : z.1 ∉ filt Y n d) :
    ∃ p : EpiTo n d × Y.obj (op (SimplexCategory.mk d)), Y.map p.1.1.op p.2 = z.1 := by
  have := (Set.ext_iff.1 (filt_succ Y n d) z.1).1 z.2
  rcases this with h | h
  · exact absurd h hz
  · obtain ⟨e, w, hw⟩ := Set.mem_iUnion.1 h
    exact ⟨(e, w), hw⟩

/-- The inverse on `filt (d+1)`. -/
def filtInvFun (z : filt Y n (d + 1)) : Pushout (latchAtt n d Y) := by
  classical
  exact if hz : z.1 ∈ filt Y n d then Pushout.inX _ ⟨z.1, hz⟩
    else Pushout.inB _ (exists_top z hz).choose

variable (hY : IsCGWHSimplicial Y) (hd : d < n)

theorem filtInvFun_inB (e : EpiTo n d) (w : Y.obj (op (SimplexCategory.mk d))) :
    filtInvFun ⟨Y.map e.1.op w, mem_filt_of Y e w⟩ = Pushout.inB _ (e, w) := by
  classical
  unfold filtInvFun
  split_ifs with hz
  · have hw := mem_degen_of_filt e hz
    exact (Pushout.inB_eq_inX (f := latchAtt n d Y) ⟨(e, w), trivial, hw⟩).symm
  · have hspec := (exists_top ⟨Y.map e.1.op w, mem_filt_of Y e w⟩ hz).choose_spec
    set p := (exists_top ⟨Y.map e.1.op w, mem_filt_of Y e w⟩ hz).choose
    have hw' : p.2 ∉ degenUnion Y d := by
      intro h'
      apply hz
      have := ndim_lt_of_degen p.1 h'
      rw [hspec] at this
      exact this
    obtain ⟨he, hww⟩ := eq_of_top hw' hspec
    exact congrArg _ (Prod.ext he hww)

theorem filtInvFun_inX (x : filt Y n d) :
    filtInvFun ⟨x.1, lt_trans x.2 (Nat.lt_succ_self d)⟩ = Pushout.inX _ x := by
  unfold filtInvFun
  rw [dite_eq_left x.2]

include hY hd in
theorem continuous_filtInvFun : Continuous (filtInvFun (Y := Y) (n := n) (d := d)) := by
  let P : Option (EpiTo n d) → Set (filt Y n (d + 1)) := fun c =>
    match c with
    | none => {z | z.1 ∈ filt Y n d}
    | some e => {z | z.1 ∈ Set.range (Y.map e.1.op)}
  refine LocallyFinite.continuous (f := P) (locallyFinite_of_finite _) ?_ (fun c => ?_) (fun c => ?_)
  · refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    have := (Set.ext_iff.1 (filt_succ Y n d) z.1).1 z.2
    rcases this with h | h
    · exact ⟨none, h⟩
    · obtain ⟨e, he⟩ := Set.mem_iUnion.1 h
      exact ⟨some e, he⟩
  · cases c with
    | none => exact (isClosed_filt hY n d).preimage continuous_subtype_val
    | some e =>
      exact (isClosedEmbedding_degen n hY (EpiTo.idx hd e)).isClosed_range.preimage
        continuous_subtype_val
  · cases c with
    | none =>
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((Pushout.inX (latchAtt n d Y)).continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2)).congr fun z => ?_
      exact (filtInvFun_inX ⟨z.1.1, z.2⟩).symm
    | some e =>
      rw [continuousOn_iff_continuous_domRestrict]
      have hemb := (isClosedEmbedding_degen n hY (EpiTo.idx hd e)).isEmbedding
      let φ := hemb.toHomeomorph
      refine ((Pushout.inB (latchAtt n d Y)).continuous.comp ((continuous_const (y := e)).prodMk
        ((φ.symm.continuous).comp (Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2)))).congr fun z => ?_
      obtain ⟨⟨z, hz1⟩, hz2⟩ := z
      obtain ⟨w, hw⟩ := hz2
      change Y.map e.1.op w = z at hw
      subst hw
      change Pushout.inB _ (e, φ.symm ⟨Y.map e.1.op w, ⟨w, rfl⟩⟩) = filtInvFun ⟨_, hz1⟩
      rw [show φ.symm ⟨Y.map e.1.op w, ⟨w, rfl⟩⟩ = w from φ.symm_apply_eq.2 rfl]
      exact (filtInvFun_inB e w).symm

/-- The forward map `Pushout → filt (d+1)`. -/
def filtFwd : C(Pushout (latchAtt n d Y), filt Y n (d + 1)) :=
  ⟨Pushout.desc (fun p => ⟨Y.map p.1.1.op p.2, mem_filt_of Y p.1 p.2⟩)
      (fun x => ⟨x.1, lt_trans x.2 (Nat.lt_succ_self d)⟩) fun _ => rfl,
    Pushout.continuous_of (Continuous.subtype_mk
      (continuous_prod_of_discrete_left.2 fun e => (Y.map e.1.op).hom.continuous) _)
      (Continuous.subtype_mk continuous_subtype_val _)⟩

include hY hd in
/-- **One step of the latching filtration is a pushout.** -/
def filtHomeo : Pushout (latchAtt n d Y) ≃ₜ filt Y n (d + 1) where
  toFun := filtFwd
  invFun := filtInvFun
  left_inv p := by
    induction p using Pushout.ind with
    | hB b => exact filtInvFun_inB b.1 b.2
    | hX x => exact filtInvFun_inX x
  right_inv z := by
    obtain ⟨z, hz⟩ := z
    by_cases h : z ∈ filt Y n d
    · change filtFwd (filtInvFun ⟨z, hz⟩) = _
      rw [show (⟨z, hz⟩ : filt Y n (d + 1)) = ⟨(⟨z, h⟩ : filt Y n d).1, lt_trans h (Nat.lt_succ_self d)⟩
        from rfl, filtInvFun_inX]
      rfl
    · have hz' := (Set.ext_iff.1 (filt_succ Y n d) z).1 hz
      rcases hz' with h' | h'
      · exact absurd h' h
      · obtain ⟨e, he⟩ := Set.mem_iUnion.1 h'
        obtain ⟨w, rfl⟩ := he
        change filtFwd (filtInvFun ⟨Y.map e.1.op w, hz⟩) = _
        rw [filtInvFun_inB]
        rfl
  continuous_toFun := (filtFwd).continuous
  continuous_invFun := continuous_filtInvFun hY hd

theorem filtHomeo_inX (x : filt Y n d) :
    (filtHomeo hY hd (Pushout.inX _ x) : Y.obj (op (SimplexCategory.mk n))) = x.1 := rfl

theorem filtHomeo_inB (p : EpiTo n d × Y.obj (op (SimplexCategory.mk d))) :
    (filtHomeo hY hd (Pushout.inB _ p) : Y.obj (op (SimplexCategory.mk n))) = Y.map p.1.1.op p.2 := rfl

end StableAdams.SimplicialSpaceRealization
