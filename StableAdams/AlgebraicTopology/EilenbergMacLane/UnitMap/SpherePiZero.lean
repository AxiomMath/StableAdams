module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomotopyGroup
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.UnreducedComparison
public import StableAdams.AlgebraicTopology.EilenbergMacLane.UnitMap.PiZeroSurjective
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PiZero
public import StableAdams.AlgebraicTopology.KTheory.Connective.StableModelSpectrum
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.LevelUniverseZero
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.OmegaSpectrum
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π₀` of the sphere spectrum is `ℤ`

* `ztVecNatIso : FinPt.toPointed ⋙ Z̃ ≅ vecModule ℤ`: the reduced free functor (`ZT`, a cokernel of coproducts) on
  finite pointed sets is `Vec ℤ`, with `[x] ↦ δ_x` (`hurewVec`). Hence `sphereChainsIso`: the reduced chains of the
  sphere levels are the `Hℤ` level modules, `Sⁿ ⋙ Z̃ ≅ levelModule ℤ n`.
* `redHomologySphereEquiv m : H̃_m(Sᵐ) ≃+ ℤ`. This uses the iterated suspension isomorphism `altValueIso`
  and the level-zero value. `homologyRedIso`: for degrees `≥ 2` unreduced and reduced homology agree, by the long
  exact sequence of the pair `(∗, X)`.
* `singHomologySphereEquiv j : H_{j+2}(|S^{j+2}|; ℤ) ≃+ ℤ`. This uses the unit quasi-isomorphism
  `K → Sing |K|`.
* **`sphereHomotopyEquiv j : π_{j+2}(|S^{j+2}|) ≃+ ℤ`**. This is the cubical Hurewicz isomorphism, using the
  connectivity `subsingleton_pi_nablaLevel`.
* **`injective_stableHomotopyGroupMap_sphereToHZ`**. Every class of `π₀(S)` lives at some level, with `sphereClass` at a common
  level `K`. The level map `π_{K+2}(|S^{K+2}|) → π_{K+2}(|Hℤ_{K+2}|)` hits a generator, since the `Hℤ` colimit legs
  are bijective (Ω-property) and `sphereClass ↦ vertexClass 1`. A surjection between two copies of `ℤ` is
  injective (`injective_of_surjective_int`).
* **`isIso_stableHomotopyGroupMap_sphereToHZ`** and **`spherePiZeroEquiv : π₀(S) ≃+ ℤ`**, with
  `sphereClass ↦ 1` (`spherePiZeroEquiv_sphereClass`).
-/

noncomputable section
open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom PtSSet
  StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ArithmeticFractureSquare.SimplicialModel HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
 StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory
  StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

namespace StableAdams.ConnectiveComplexKTheory.HZ.Classify
open StableAdams.ConnectiveComplexKTheory.HZ

abbrev RZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- A point of `X` as an element of the underlying pointed set. -/
abbrev ptE {X : FinPt} (x : X.Elt) : (FinPt.toPointed.{0}.obj X).X := (⟨x⟩ : ULift X.Elt)

/-- The underlying point of an element of `toPointed X`. -/
abbrev dn {X : FinPt} (x : (FinPt.toPointed.{0}.obj X).X) : X.Elt := (x : ULift X.Elt).down

/-- The class `[x] ∈ Z̃(X)` of a point. -/
def ztGen (X : FinPt) (x : X.Elt) : (ZT RZ).obj (FinPt.toPointed.obj X) :=
  (Sigma.ι (fun _ : (FinPt.toPointed.obj X).X => RZ) (ptE x) ≫
    cokernel.π (ptSummand RZ (FinPt.toPointed.obj X))).hom (1 : ℤ)

lemma ι_ptSummand (X : FinPt) :
    Sigma.ι (fun _ : PUnit.{1} => RZ) PUnit.unit ≫ ptSummand RZ (FinPt.toPointed.obj X) =
      Sigma.ι (fun _ : (FinPt.toPointed.obj X).X => RZ) (ptE (0 : X.Elt)) := by
  simp [ptSummand, sigmaConst, ptFun]
  rfl

lemma ztGen_zero (X : FinPt) : ztGen X 0 = 0 := by
  have h := cokernel.condition (ptSummand RZ (FinPt.toPointed.obj X))
  have h2 := congrArg (fun g => g ≫ cokernel.π (ptSummand RZ (FinPt.toPointed.obj X)))
    (ι_ptSummand X)
  simp only [Category.assoc, h, comp_zero] at h2
  have h3 := congrArg (fun g => g.hom (1 : ℤ)) h2
  exact h3.symm

lemma ztGen_ext {X : FinPt} {A : ModuleCat.{0} ℤ} {g g' : (ZT RZ).obj (FinPt.toPointed.obj X) ⟶ A}
    (h : ∀ x, g.hom (ztGen X x) = g'.hom (ztGen X x)) : g = g' := by
  refine coequalizer.hom_ext (Sigma.hom_ext _ _ fun x => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact h x.down

lemma ZT_map_ztGen {X Y : FinPt} (f : X ⟶ Y) (x : X.Elt) :
    ((ZT RZ).map (FinPt.toPointed.map f)).hom (ztGen X x) = ztGen Y (f.toFun x) := by
  unfold ztGen
  change ((Sigma.ι (fun _ : (FinPt.toPointed.obj X).X => RZ) (ptE x) ≫
    cokernel.π (ptSummand RZ (FinPt.toPointed.obj X))) ≫ (ZT RZ).map (FinPt.toPointed.map f)).hom 1 = _
  erw [Category.assoc, π_ZT_map, ← Category.assoc]
  congr 2
  simp [sigmaConst]
  rfl

/-- `Z̃(X) → Vec ℤ X`, `[x] ↦ δ_x`. -/
def toVecHom (X : FinPt) : (ZT RZ).obj (FinPt.toPointed.obj X) ⟶ (vecModule ℤ).obj X :=
  cokernel.desc _ (Sigma.desc fun x => (ModuleCat.ofHom
      (LinearMap.toSpanSingleton ℤ (Vec ℤ X) (hurewVec (dn x))) : RZ ⟶ (vecModule ℤ).obj X)) (by
    refine Sigma.hom_ext _ _ fun u => ?_
    erw [← Category.assoc, ι_ptSummand, Sigma.ι_desc, comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℤ) • hurewVec (0 : X.Elt) = 0
    rw [one_smul, hurewVec_zero]; rfl)

lemma toVecHom_gen (X : FinPt) (x : X.Elt) : (toVecHom X).hom (ztGen X x) = hurewVec x := by
  unfold ztGen
  change ((Sigma.ι (fun _ : (FinPt.toPointed.obj X).X => RZ) (ptE x) ≫
    cokernel.π (ptSummand RZ (FinPt.toPointed.obj X))) ≫ toVecHom X).hom 1 = _
  erw [Category.assoc, toVecHom, cokernel.π_desc, Sigma.ι_desc]
  change (1 : ℤ) • hurewVec x = hurewVec x
  rw [one_smul]

/-- Evaluation of a vector at a coordinate. -/
def evalVec {X : FinPt} (s : X.Elt) : Vec ℤ X →+ ℤ := ⟨⟨fun v => v.1 s, rfl⟩, fun _ _ => rfl⟩

/-- `Vec ℤ X → Z̃(X)`, `v ↦ Σ v(x)[x]`. -/
def fromVecHom (X : FinPt) : (vecModule ℤ).obj X ⟶ (ZT RZ).obj (FinPt.toPointed.obj X) :=
  ∑ x : X.Elt, (ModuleCat.ofHom (evalVec x).toIntLinearMap : (vecModule ℤ).obj X ⟶ RZ) ≫
    Sigma.ι (fun _ : (FinPt.toPointed.obj X).X => RZ) (ptE x) ≫ cokernel.π (ptSummand RZ (FinPt.toPointed.obj X))

lemma fromVecHom_apply (X : FinPt) (v : Vec ℤ X) :
    (fromVecHom X).hom v = ∑ x, v.1 x • ztGen X x := by
  unfold fromVecHom
  erw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [ModuleCat.hom_comp, LinearMap.comp_apply]
  change (Sigma.ι (fun _ : (FinPt.toPointed.obj X).X => RZ) (ptE x) ≫
    cokernel.π (ptSummand RZ (FinPt.toPointed.obj X))).hom (v.1 x) = _
  unfold ztGen
  have h := LinearMap.map_smul (Sigma.ι (fun _ : (FinPt.toPointed.obj X).X => RZ) (ptE x) ≫
    cokernel.π (ptSummand RZ (FinPt.toPointed.obj X))).hom (v.1 x) (1 : ℤ)
  rw [smul_eq_mul, mul_one] at h
  exact h.trans (int_smul_eq_zsmul _ _ _)

lemma vec_eq_sum (X : FinPt) (v : Vec ℤ X) : ∑ x, v.1 x • hurewVec x = v := by
  apply Subtype.ext; funext s
  have := map_sum (evalVec s) (fun x => v.1 x • hurewVec x) Finset.univ
  change (evalVec s) (∑ x, v.1 x • hurewVec x) = v.1 s
  rw [this]
  change ∑ x, v.1 x * (hurewVec x).1 s = v.1 s
  simp only [hurewVec, mul_ite, mul_one, mul_zero]
  by_cases hs : s = 0
  · subst hs
    rw [v.2]
    refine Finset.sum_eq_zero fun x _ => ?_
    exact ite_eq_right_iff.2 fun h => absurd h.1.symm h.2
  · rw [Finset.sum_eq_single s]
    · simp [hs]
    · intro b _ hb; simp [Ne.symm hb]
    · simp

/-- **`Z̃(X) ≅ Vec ℤ X`.** -/
def ztVecIso (X : FinPt) : (ZT RZ).obj (FinPt.toPointed.obj X) ≅ (vecModule ℤ).obj X where
  hom := toVecHom X
  inv := fromVecHom X
  hom_inv_id := ztGen_ext fun x => by
    rw [ModuleCat.comp_apply, toVecHom_gen, fromVecHom_apply]
    change _ = ztGen X x
    by_cases hx : x = 0
    · subst hx; rw [ztGen_zero]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hurewVec_zero]; simp
    · rw [Finset.sum_eq_single x]
      · simp [hurewVec, hx]
      · intro b _ hb; simp [hurewVec, hb]
      · simp
  inv_hom_id := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change (toVecHom X).hom ((fromVecHom X).hom v) = v
    erw [fromVecHom_apply, map_sum]
    simp only [map_zsmul, toVecHom_gen]
    exact vec_eq_sum X v

/-- **The reduced free functor on finite pointed sets is `Vec ℤ`**, naturally. -/
def ztVecNatIso : FinPt.toPointed.{0} ⋙ ZT RZ ≅ vecModule ℤ :=
  NatIso.ofComponents ztVecIso fun {X Y} f => ztGen_ext fun x => by
    change (toVecHom Y).hom (((ZT RZ).map (FinPt.toPointed.map f)).hom (ztGen X x)) =
      push f ((toVecHom X).hom (ztGen X x))
    rw [ZT_map_ztGen, toVecHom_gen, toVecHom_gen, push_hurewVec]

/-! ### The reduced chains of the sphere levels are the `Hℤ` level modules -/

/-- `Sⁿ ⋙ Z̃ ≅ levelModule ℤ n`, by `Z̃ ≅ Vec ℤ` (`ztVecNatIso`). -/
def sphereChainsIso (n : ℕ) : sphereSpec.E n ⋙ ZT RZ ≅ levelModule ℤ n :=
  NatIso.ofComponents (fun K => (ztVecNatIso).app ((sphere n).obj K)) (fun {K L} θ => by
    have := (ztVecNatIso).hom.naturality ((sphere n).map θ)
    exact this)

/-- `H_m(alt levelModule ℤ m) ≃+ ℤ` (suspension isomorphisms and level-zero value). -/
def altValueEquivZ (m : ℕ) :
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj (levelModule ℤ m)).homology m ≃+ ℤ :=
  ((altValueIso ℤ m ≪≫ ((mooreHE (levelModule ℤ 0)).toHomologyIso 0).symm ≪≫
      mooreZeroHomologyIso ℤ).toLinearEquiv.toAddEquiv).trans
    ((mooreZeroEquiv (levelModule ℤ 0)).trans (vecOneEquiv ℤ))

/-- **`H̃_m(Sᵐ) ≃+ ℤ`** (reduced simplicial chains). -/
def redHomologySphereEquiv (m : ℕ) : (redChains RZ (sphereSpec.E m)).homology m ≃+ ℤ :=
  (HomologicalComplex.homologyMapIso
      ((AlgebraicTopology.alternatingFaceMapComplex _).mapIso (sphereChainsIso m)) m).toLinearEquiv.toAddEquiv.trans
    (altValueEquivZ m)

/-- For `j ≥ 2`, unreduced and reduced homology of a pointed simplicial set agree. -/
def homologyRedIso (X : PtSSet.{0}) (j : ℕ) :
    (PtSSet.toSSet.obj X).homology RZ (j + 2) ≅ (redChains RZ X).homology (j + 2) := by
  have hm : Mono ((ptPair X).homologyπ RZ (j + 2)) :=
    ((ptPair X).homology_exact₂ RZ (j + 2)).mono_g
      ((ptSSet.isZero_homology_of_hasDimensionLT RZ (j + 2) 1 (by omega)).eq_of_src _ _)
  have he : Epi ((ptPair X).homologyπ RZ (j + 2)) :=
    ((ptPair X).homology_exact₃ RZ (j + 2) (j + 1) rfl).epi_f
      ((ptSSet.isZero_homology_of_hasDimensionLT RZ (j + 1) 1 (by omega)).eq_of_tgt _ _)
  have hi : IsIso ((ptPair X).homologyπ RZ (j + 2)) := @isIso_of_mono_of_epi _ _ _ _ _ _ hm he
  exact @asIso _ _ _ _ ((ptPair X).homologyπ RZ (j + 2)) hi ≪≫
    HomologicalComplex.homologyMapIso (redChainsIsoPair RZ X) (j + 2)

/-- The realized `m`-th sphere level. -/
abbrev sphReal (m : ℕ) : TopCat.{0} := SSet.toTop.obj (PtSSet.toSSet.obj (sphereSpec.E m))

/-- **`H_{j+2}(|S^{j+2}|; ℤ) ≃+ ℤ`** for singular homology: the unit quasi-isomorphism
`K → Sing |K|`, `homologyRedIso` and `redHomologySphereEquiv`. -/
def singHomologySphereEquiv (j : ℕ) :
    ((TauCeti.singularChains ℤ).obj (TopCat.of (sphReal (j + 2) : Type))).homology (j + 2) ≃+ ℤ := by
  have := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit ℤ (PtSSet.toSSet.obj (sphereSpec.E (j + 2))) (j + 2)
  exact ((asIso (SSet.homologyMap (sSetTopAdj.unit.app (PtSSet.toSSet.obj (sphereSpec.E (j + 2))))
      (ModuleCat.of ℤ ℤ) (j + 2))).symm ≪≫ homologyRedIso (sphereSpec.E (j + 2)) j).toLinearEquiv.toAddEquiv.trans
    (redHomologySphereEquiv (j + 2))

/-- **`π_{j+2}(|S^{j+2}|, ∗) ≃+ ℤ`** (written additively): the cubical Hurewicz isomorphism, valid since the
realized sphere level is `(j+1)`-connected (`subsingleton_pi_nablaLevel`). -/
def sphereHomotopyEquiv (j : ℕ) :
    _root_.Additive (_root_.HomotopyGroup (Fin (j + 2)) (sphReal (j + 2)) (PtSSet.realBase (sphereSpec.E (j + 2)))) ≃+ ℤ :=
  AddEquiv.trans (HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (n := j) (X := sphReal (j + 2))
      (x := PtSSet.realBase (sphereSpec.E (j + 2)))
      (fun i hi => subsingleton_pi_nablaLevel sphereGamma (j + 2) i hi))
    (singHomologySphereEquiv j)

/-! ### `π₀(S) → π₀(Hℤ)` is an isomorphism -/

/-- A surjective additive map between two copies of `ℤ` is injective. -/
theorem injective_of_surjective_int {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (eA : A ≃+ ℤ) (eB : B ≃+ ℤ) (hf : Function.Surjective f) : Function.Injective f := by
  let g : ℤ →+ ℤ := eB.toAddMonoidHom.comp (f.comp eA.symm.toAddMonoidHom)
  have hg : Function.Surjective g := eB.surjective.comp (hf.comp eA.symm.surjective)
  have hgn : ∀ n : ℤ, g n = n * g 1 := fun n => by
    have := map_zsmul g n 1; rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
  obtain ⟨n, hn⟩ := hg 1
  have h1 : g 1 ≠ 0 := fun h => by rw [hgn, h, mul_zero] at hn; exact zero_ne_one hn
  have ginj : Function.Injective g := fun a b hab => by
    rw [hgn a, hgn b] at hab; exact mul_right_cancel₀ h1 hab
  intro a b hab
  apply eA.injective
  apply ginj
  change eB (f (eA.symm (eA a))) = eB (f (eA.symm (eA b)))
  rw [eA.symm_apply_apply, eA.symm_apply_apply, hab]

/-- The `k`-th group of the `q = 0` stable diagram of the sphere is `ℤ`. -/
def sphereDiagramEquiv (k : ℕ) : (sphereSpec.stableDiagram 0).obj k ≃+ ℤ := by
  have h : Spectrum.stableN0 0 + k = Spectrum.stableS0 0 + k + 2 := by
    rw [show Spectrum.stableN0 0 = 2 by decide, show Spectrum.stableS0 0 = 0 by decide]; omega
  change _root_.Additive (_root_.HomotopyGroup (Fin (Spectrum.stableS0 0 + k + 2))
    (SSet.toTop.obj (PtSSet.toSSet.obj (sphereSpec.E (Spectrum.stableN0 0 + k))))
    (sphereSpec.rb (Spectrum.stableN0 0 + k))) ≃+ ℤ
  rw [h]
  exact sphereHomotopyEquiv (Spectrum.stableS0 0 + k)

/-- The `k`-th group of the `q = 0` stable diagram of `Hℤ` is `π₀(Hℤ) ≅ ℤ` (Ω-property). -/
def hzDiagramEquiv (k : ℕ) : (HZ.stableDiagram 0).obj k ≃+ ℤ :=
  (AddEquiv.ofBijective (colimit.ι (HZ.stableDiagram 0) k).hom
      (OmegaSpectrumReplacement.bijective_colimit_ι_of_isOmegaSpectrum (isOmegaSpectrum_HM ℤ) 0 k)).trans
    (vertexAddEquiv ℤ).symm

theorem hzDiagramEquiv_apply (k : ℕ) (b : (HZ.stableDiagram 0).obj k) :
    vertexAddEquiv ℤ (hzDiagramEquiv k b) = (colimit.ι (HZ.stableDiagram 0) k).hom b := by
  change vertexAddEquiv ℤ ((vertexAddEquiv ℤ).symm ((colimit.ι (HZ.stableDiagram 0) k).hom b)) = _
  exact AddEquiv.apply_symm_apply _ _

/-- **`π₀(sphereToHZ)` is injective.** -/
theorem injective_stableHomotopyGroupMap_sphereToHZ : Function.Injective (Spectrum.stableHomotopyGroupMap sphereToHZ 0).hom := by
  let F := sphereSpec.stableDiagram 0
  let G := HZ.stableDiagram 0
  let α := Spectrum.stableDiagramMap sphereToHZ 0
  have hsq : ∀ k (y : F.obj k), (Spectrum.stableHomotopyGroupMap sphereToHZ 0).hom ((colimit.ι F k).hom y) =
      (colimit.ι G k).hom ((α.app k).hom y) := fun k y => by
    change (colimit.ι F k ≫ colimMap α).hom y = _
    rw [ι_colimMap]; rfl
  obtain ⟨m, y0, hy0⟩ := Concrete.colimit_exists_rep F sphereClass
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, y, rfl⟩ := Concrete.colimit_exists_rep F x
  let K := k + m
  let yK := (F.map (homOfLE (Nat.le_add_right k m))).hom y
  let y0K := (F.map (homOfLE (Nat.le_add_left m k))).hom y0
  have hyK : (colimit.ι F K).hom yK = (colimit.ι F k).hom y := colimit.w_apply F _ y
  have hy0K : (colimit.ι F K).hom y0K = sphereClass := (colimit.w_apply F _ y0).trans hy0
  -- the generator
  have hgen : hzDiagramEquiv K ((α.app K).hom y0K) = 1 := by
    apply (vertexAddEquiv ℤ).injective
    rw [hzDiagramEquiv_apply, ← hsq, hy0K, stableHomotopyGroupMap_sphereToHZ_class, vertexAddEquiv_apply]
  have hsurj : Function.Surjective (α.app K).hom := fun b => by
    refine ⟨(hzDiagramEquiv K b) • y0K, ?_⟩
    apply (hzDiagramEquiv K).injective
    rw [map_zsmul, map_zsmul, hgen, smul_eq_mul, mul_one]
  have hinj := injective_of_surjective_int (α.app K).hom (sphereDiagramEquiv K)
    (hzDiagramEquiv K) hsurj
  have hzero : (α.app K).hom yK = 0 := by
    apply (OmegaSpectrumReplacement.bijective_colimit_ι_of_isOmegaSpectrum (isOmegaSpectrum_HM ℤ) 0 K).1
    rw [map_zero, ← hsq, hyK]; exact hx
  rw [← hyK, (injective_iff_map_eq_zero _).1 hinj yK hzero, map_zero]
  rfl

/-- **`π₀(S) → π₀(Hℤ)` is an isomorphism.** -/
instance isIso_stableHomotopyGroupMap_sphereToHZ : IsIso (Spectrum.stableHomotopyGroupMap sphereToHZ 0) :=
  (ConcreteCategory.isIso_iff_bijective _).2 ⟨injective_stableHomotopyGroupMap_sphereToHZ, surjective_stableHomotopyGroupMap_sphereToHZ⟩

/-- **`π₀(S) ≃+ ℤ`**, with `sphereClass ↦ 1`. -/
def spherePiZeroEquiv : sphereSpec.stableHomotopyGroup 0 ≃+ ℤ :=
  (AddEquiv.ofBijective (Spectrum.stableHomotopyGroupMap sphereToHZ 0).hom
      ⟨injective_stableHomotopyGroupMap_sphereToHZ, surjective_stableHomotopyGroupMap_sphereToHZ⟩).trans (vertexAddEquiv ℤ).symm

theorem spherePiZeroEquiv_sphereClass : spherePiZeroEquiv sphereClass = 1 := by
  apply (vertexAddEquiv ℤ).injective
  change vertexAddEquiv ℤ ((vertexAddEquiv ℤ).symm ((Spectrum.stableHomotopyGroupMap sphereToHZ 0).hom sphereClass)) = _
  rw [AddEquiv.apply_symm_apply, stableHomotopyGroupMap_sphereToHZ_class, vertexAddEquiv_apply]

instance isIso_stableHomotopyGroupMap_spQMap_sphereToHZ : IsIso (Spectrum.stableHomotopyGroupMap (spQMap sphereToHZ) 0) :=
  isIso_stableHomotopyGroupMap_sphereToHZ

end StableAdams.ConnectiveComplexKTheory.HZ.Classify
