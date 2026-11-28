/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.AffineReduction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.AffineStalk
import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.Equalizer

@[expose] public section

/-!
# The stalk formula for closed immersions

Let `f : X ⟶ Y` be a closed immersion.

* **`liftsAt_closedImmersion`**: every affine étale neighbourhood of a geometric point of `X`
  lifts. Choose an affine open `U ∋ ȳ` of `Y`. Then `V = f⁻¹ U` is affine and
  `Γ(U) ⟶ Γ(V)` is surjective (`Scheme.Hom.app_surjective`). Shrink the neighbourhood to an
  affine open inside the preimage of `V`. Apply `liftsAt_specClosed` to
  `Spec Γ(V) ⟶ Spec Γ(U)`, and transport the result along the open immersions `fromSpec`, using
  the square `SpecMap_appLE_fromSpec`.
* **`isIso_stalkMap_closedImmersion`**: for every closed immersion `f` and every sheaf `F` on `X`,
  with any coefficients, `stalkMap : (f_* F)_{f∘x̄} ⟶ F_x̄` is an isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology CommRingCat

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y : Scheme.{u}} {f : X ⟶ Y} [IsClosedImmersion f] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] {yb : Spec (.of Ω) ⟶ Y}

/-- **Affine étale neighbourhoods lift along a closed immersion.** -/
theorem liftsAt_closedImmersion (xb : FibPt f yb) (R : CommRingCat.{u}) (h : Spec R ⟶ X)
    (hh : Etale h) (v : (X.pointSmallEtale xb.1).fiber.obj (etOf h hh)) :
    LiftsAt xb (etOf h hh) v := by
  let v0 : CategoryTheory.Over.mk xb.1 ⟶ (Scheme.Etale.forget X).obj (etOf h hh) := v
  obtain ⟨vl, hvl⟩ : ∃ vl : Spec (.of Ω) ⟶ Spec R, vl = v0.left := ⟨_, rfl⟩
  have hv0 : vl ≫ h = xb.1 := hvl ▸ CategoryTheory.Over.w v0
  let p0 : Spec (.of Ω) := (default : PrimeSpectrum Ω)
  have hpt : ∀ p : Spec (.of Ω), p = p0 := fun p => Subsingleton.elim (α := PrimeSpectrum Ω) p p0
  -- affine opens `U ∋ ȳ` and `V = f⁻¹ U`
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := yb p0) (U := ⊤) trivial
  let V : X.Opens := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let φ : Γ(Y, U) ⟶ Γ(X, V) := f.appLE U V le_rfl
  have hsq : Spec.map φ ≫ hU.fromSpec = hV.fromSpec ≫ f := hU.SpecMap_appLE_fromSpec f hV le_rfl
  have hsurj : Function.Surjective φ := by
    have := f.app_surjective U hU
    rwa [← Scheme.Hom.appLE_eq_app] at this
  -- the point lies over `V`
  have hxV : xb.1 p0 ∈ V := by
    show f (xb.1 p0) ∈ U
    rw [← scheme_comp_apply, xb.2]
    exact hyU
  -- shrink the neighbourhood into `h⁻¹ V`
  obtain ⟨R', ι, hι, ⟨x', hx'⟩, hιV⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := Spec R) (x := vl p0) (U := h ⁻¹ᵁ V)
    (show h (vl p0) ∈ V by
      have e : h (vl p0) = xb.1 p0 := congrArg (fun φ => φ p0) hv0
      rw [e]; exact hxV)
  have hrV : Set.range (ι ≫ h) ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    exact hιV ⟨t, rfl⟩
  let k : Spec R' ⟶ Spec Γ(X, V) := IsOpenImmersion.lift hV.fromSpec (ι ≫ h) hrV
  have hk : k ≫ hV.fromSpec = ι ≫ h := IsOpenImmersion.lift_fac _ _ _
  have hkEt : Etale k := by
    have : Etale (k ≫ hV.fromSpec) := by rw [hk]; infer_instance
    exact Etale.of_comp k hV.fromSpec
  have hr0 : Set.range vl ⊆ Set.range ι := by
    rintro _ ⟨p, rfl⟩
    rw [hpt p]
    exact ⟨x', hx'⟩
  let l : Spec (.of Ω) ⟶ Spec R' := IsOpenImmersion.lift ι vl hr0
  have hl : l ≫ ι = vl := IsOpenImmersion.lift_fac _ _ _
  -- the affine closed immersion `Spec Γ(V) ⟶ Spec Γ(U)`
  let : Algebra Γ(Y, U) Γ(X, V) := φ.hom.toAlgebra
  let xb' : Spec (.of Ω) ⟶ Spec Γ(X, V) := l ≫ k
  have hxb' : xb' ≫ hV.fromSpec = xb.1 := by
    change (l ≫ k) ≫ hV.fromSpec = xb.1
    rw [Category.assoc, hk, ← Category.assoc, hl, hv0]
  let yb' : Spec (.of Ω) ⟶ Spec Γ(Y, U) := xb' ≫ Spec.map φ
  have hyb' : yb' ≫ hU.fromSpec = yb := by
    change (xb' ≫ Spec.map φ) ≫ hU.fromSpec = yb
    rw [Category.assoc, hsq, ← Category.assoc, hxb']
    exact xb.2
  let xbF : FibPt (specClosed Γ(Y, U) Γ(X, V)) yb' := ⟨xb', rfl⟩
  let v1 : ((Spec Γ(X, V)).pointSmallEtale xbF.1).fiber.obj (etOf k hkEt) :=
    CategoryTheory.Over.homMk l rfl
  obtain ⟨W', w', g', hg'⟩ := liftsAt_specClosed hsurj xbF R' k hkEt v1
  -- transport back to `Y`
  have hWet : Etale (W'.hom ≫ hU.fromSpec) := by
    have : Etale W'.hom := W'.prop
    infer_instance
  let W : Y.Etale := etOf (W'.hom ≫ hU.fromSpec) hWet
  let w0' : CategoryTheory.Over.mk yb' ⟶ (Scheme.Etale.forget _).obj W' := w'
  let w : (Y.pointSmallEtale yb).fiber.obj W :=
    CategoryTheory.Over.homMk w0'.left (by
      change w0'.left ≫ W'.hom ≫ hU.fromSpec = yb
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ hU.fromSpec) (CategoryTheory.Over.w w0')).trans hyb'))
  have hrU : Set.range (pullback.snd (W'.hom ≫ hU.fromSpec) f) ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    show f (pullback.snd (W'.hom ≫ hU.fromSpec) f t) ∈ U
    have e : f (pullback.snd (W'.hom ≫ hU.fromSpec) f t) =
        hU.fromSpec (W'.hom (pullback.fst (W'.hom ≫ hU.fromSpec) f t)) :=
      (congrArg (fun φ => φ t) (pullback.condition (f := W'.hom ≫ hU.fromSpec) (g := f))).symm
    exact (Set.ext_iff.1 hU.range_fromSpec _).1 ⟨_, e.symm⟩
  let m2 := IsOpenImmersion.lift hV.fromSpec (pullback.snd (W'.hom ≫ hU.fromSpec) f) hrU
  have hm2 : m2 ≫ hV.fromSpec = pullback.snd _ _ := IsOpenImmersion.lift_fac _ _ _
  have hcomm : pullback.fst (W'.hom ≫ hU.fromSpec) f ≫ W'.hom = m2 ≫ Spec.map φ := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, hsq, pullback.condition,
      ← Category.assoc m2, hm2]
  let m : pullback (W'.hom ≫ hU.fromSpec) f ⟶ pullback W'.hom (specClosed Γ(Y, U) Γ(X, V)) :=
    pullback.lift _ _ hcomm
  have hg'w : g'.left ≫ k = pullback.snd W'.hom (specClosed Γ(Y, U) Γ(X, V)) :=
    MorphismProperty.Over.w g'
  let g : (etPull f).obj W ⟶ etOf h hh :=
    MorphismProperty.Over.homMk (m ≫ g'.left ≫ ι) (by
      change (m ≫ g'.left ≫ ι) ≫ h = pullback.snd (W'.hom ≫ hU.fromSpec) f
      have e1 : (m ≫ g'.left ≫ ι) ≫ h = m ≫ (g'.left ≫ k) ≫ hV.fromSpec := by
        exact (Category.assoc _ _ _).trans (congrArg (m ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (g'.left ≫ ·) hk.symm).trans (Category.assoc _ _ _).symm)))
      have e2 : m ≫ (g'.left ≫ k) ≫ hV.fromSpec =
          m ≫ pullback.snd W'.hom (specClosed Γ(Y, U) Γ(X, V)) ≫ hV.fromSpec :=
        congrArg (fun φ => m ≫ φ ≫ hV.fromSpec) hg'w
      have e3 : m ≫ pullback.snd W'.hom (specClosed Γ(Y, U) Γ(X, V)) ≫ hV.fromSpec =
          m2 ≫ hV.fromSpec :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ hV.fromSpec) (pullback.lift_snd _ _ _))
      exact e1.trans (e2.trans (e3.trans hm2)))
  refine ⟨W, w, g, CategoryTheory.Over.OverMorphism.ext ?_⟩
  change (liftPt xb w).left ≫ m ≫ g'.left ≫ ι = v0.left
  obtain ⟨L, hL⟩ : ∃ L, L = (liftPt xb w).left := ⟨_, rfl⟩
  have hLf : L ≫ pullback.fst (W'.hom ≫ hU.fromSpec) f = w0'.left := hL ▸ pullback.lift_fst _ _ _
  have hLs : L ≫ pullback.snd (W'.hom ≫ hU.fromSpec) f = xb.1 := hL ▸ pullback.lift_snd _ _ _
  obtain ⟨L', hL'⟩ : ∃ L', L' = (liftPt xbF w').left := ⟨_, rfl⟩
  have hL'f : L' ≫ pullback.fst W'.hom (specClosed Γ(Y, U) Γ(X, V)) = w0'.left :=
    hL' ▸ pullback.lift_fst _ _ _
  have hL's : L' ≫ pullback.snd W'.hom (specClosed Γ(Y, U) Γ(X, V)) = xb' :=
    hL' ▸ pullback.lift_snd _ _ _
  have hmf : m ≫ pullback.fst W'.hom (specClosed Γ(Y, U) Γ(X, V)) =
      pullback.fst (W'.hom ≫ hU.fromSpec) f := pullback.lift_fst _ _ _
  have hms : m ≫ pullback.snd W'.hom (specClosed Γ(Y, U) Γ(X, V)) = m2 := pullback.lift_snd _ _ _
  have hlift : L ≫ m = L' := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) hmf).trans (hLf.trans hL'f.symm))
    · apply (cancel_mono hV.fromSpec).1
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (L ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (· ≫ hV.fromSpec) hms).trans hm2))).trans ?_
      exact hLs.trans (hxb'.symm.trans (congrArg (· ≫ hV.fromSpec) hL's).symm)
  have hv1 : (liftPt xbF w').left ≫ g'.left = l :=
    congrArg (fun φ : CategoryTheory.Over.mk xbF.1 ⟶
      (Scheme.Etale.forget _).obj (etOf k hkEt) => φ.left) hg'
  rw [← hL] at *
  rw [← hL'] at hv1
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ g'.left ≫ ι) hlift).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ ι) hv1).trans (hl.trans hvl)

/-- **The stalk formula for closed immersions**: `(f_* F)_{f∘x̄} ≅ F_x̄`. -/
theorem isIso_stalkMap_closedImmersion (C : Type*) [Category C] [HasColimitsOfSize.{u, u} C]
    (xb : FibPt f yb) (F : Sheaf X.smallEtaleTopology C) : IsIso (stalkMap C xb F) :=
  isIso_stalkMap_closedImmersion_of_spec C xb
    (fun R h hh v => liftsAt_closedImmersion xb R h hh v) F

end Constructible

end StableAdams.EtaleHomotopyType
