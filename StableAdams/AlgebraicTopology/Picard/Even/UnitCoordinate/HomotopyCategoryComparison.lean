module

public import StableAdams.AlgebraicTopology.Picard.PLocal.TensorUnit
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.EquivLocalization
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitEndomorphism
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.UnitLoopCoordinate
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.BaseTriangleFactorization
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.UnitEndomorphisms.EckmannHilton
import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.CategoricalEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibrationPrism
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.UnitEndomorphisms.SegalCoordinates
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.UnitEndomorphisms.Commutative
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual original-core unit and the native `HP` unit coordinate

For the actual central `p`-local presentation `pres p = N(specY W_{J_p}) → N(Fin_*)`
(`StableAdams.AlgebraicPermutativeCategories.PicardCore.pres`, with `pres_monoidal p`), its original fibre `F = fib (pres p) ⟨1⟩` and the
native monoidal homotopy category `HP p` (`StableAdams.PLocalPicardGroup.InvertibleSpectra.HP`, underlying `(cofLocW p).Localization`
with `cofLocW p = WCW (WJp p)`):

* **`gF p : F ⟶ L(CofSp, W_{J_p})`**, the retained comparison `fibreIso p` followed by
  `LMap fib1` (`spec_fibre_jInv`), and **`gF_isCatEquivJ`** (a `J`-inverse pair);
* **`Φ p : h₂F ⥤ HP p`** `:= hMap (gF p) ⋙ (lamEquiv (cofLocW p)).inverse`, an equivalence (`h2_isEquivalence` and `HoLL.lamEquiv`); **`gF_vtx`**, **`ΦvtxIso`**: on the actual vertex of a family
  `A`, `Φ [vtx A] ≅ Q (fib1 A)`;
* **`unitImage hU`**: for an explicit `hU : InvertibleComponents.Unit (qP (pres p) _) uU`, an isomorphism
  `vF (coreVertex uU) ≅ [vtx unitFam]` in `h₂F`, from the actual unit edge (`unit_edge`), the actual
  transport-cylinder edge `cylE unit0` of the empty family and the triviality of `h₂F_⟨0⟩`;
* **`unitImageIso hU : Φ (vF (coreVertex uU)) ≅ 𝟙_ (HP p)`** (`fib1 unitFam = 𝟙_ CofSp`);
* **`coordWith ι : End (vF u) ≃* R p`**, `f ↦ unitEndEquiv p (ι.inv ≫ Φ.map f ≫ ι.hom)` for ANY
  `ι : Φ (vF u) ≅ 𝟙_ (HP p)`;
  **`origUnitEndCoord hU`**, **`origUnitAutCoord hU : Aut (vF u) ≃* (R p)ˣ`**,
  **`origUnitLoopCoord hU : π₀ (LMap x x) ≃* (R p)ˣ`** (with the `unitLoopCoordinate`), and the
  value on the positive edge of a loop (**`origUnitLoopCoord_mk`**).

Composition convention: Mathlib `End`/`Aut` multiplication `f * g = g ≫ f`; all maps are `MulEquiv`s, so
the identity goes to `1`, inverses to inverses, products to products.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory

noncomputable section

namespace StableAdams.PicardCoreUnitCoordinate

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.PicardGammaSpace
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.PLocalPicardGroup.InvertibleSpectra

variable (p : ℕ)

/-- The actual presentation. -/
abbrev Pp := StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p

/-- Its symmetric monoidal presentation property. -/
abbrev hmP := StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p

instance fibQ1 : (InvertibleFiberCore.presentationFibre (Pp p)).Quasicategory :=
  StableAdams.PicardFundamentalGroup.fibQn (Pp p) (hmP p) 1

/-! ### The comparison functor -/

/-- The retained comparison `F ⟶ L(CofSp, W_{J_p})`. -/
def gF : InvertibleFiberCore.presentationFibre (Pp p) ⟶ StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.LL (cofLocW p) :=
  (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).hom ≫
    StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.LMap (fib1 (C := CofSp)) (fib1_rel (cofLocW p))

/-- The constant `J`-homotopy. -/
def jRefl {K X : SSet.{1}} (a : K ⟶ X) : JHomotopy a a where
  H := CartesianMonoidalCategory.fst _ _ ≫ a
  h₀ := by rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  h₁ := by rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

lemma jInvPair_iso {X Y : SSet.{1}} (e : X ≅ Y) : JInvPair e.hom :=
  ⟨e.inv, ⟨by rw [e.hom_inv_id]; exact jRefl _⟩, ⟨by rw [e.inv_hom_id]; exact jRefl _⟩⟩

theorem gF_isCatEquivJ : JInv.IsCatEquivJ (gF p) := by
  have h : JInvPair (gF p) := (jInvPair_iso (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p)).comp
    (spec_fibre_jInv (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p))
  obtain ⟨g, ⟨B⟩, ⟨A⟩⟩ := h
  exact JInv.isCatEquivJ_of_jInverse (gF p) g A B

instance hMap_gF_isEquivalence : (hMap (gF p)).IsEquivalence :=
  StableAdams.PicardFundamentalGroup.h2_isEquivalence _ (gF_isCatEquivJ p)

/-- **The comparison functor** `h₂F ⥤ HP p`. -/
def Φ : h2 (InvertibleFiberCore.presentationFibre (Pp p)) ⥤ (cofLocW p).Localization :=
  hMap (gF p) ⋙ (StableAdams.SmashingLocalization.HoLL.lamEquiv (cofLocW p)).inverse

instance Φ_isEquivalence : (Φ p).IsEquivalence := by
  unfold Φ; infer_instance

/-- `gF` on the actual vertex of a family. -/
theorem gF_vtx (A : SObj CofSp 1) :
    (gF p).app _ (StableAdams.AlgebraicPermutativeCategories.PicardCore.vtx p A) =
      StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ellv (cofLocW p) ((fib1 (C := CofSp)).obj A) := by
  change (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.LMap (fib1 (C := CofSp)) (fib1_rel (cofLocW p))).app _
      ((StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).hom.app _ ((StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).inv.app _
        (StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ellv (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p) A))) = _
  rw [show (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).hom.app _ ((StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).inv.app _
      (StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ellv (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p) A)) =
      StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ellv (StableAdams.AlgebraicPermutativeCategories.PicardCore.W1 p) A from
    ConcreteCategory.congr_hom (NatTrans.congr_app (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreIso p).inv_hom_id _) _]
  exact StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.LMap_ellv _ _ A

/-- **`Φ [vtx A] ≅ Q (fib1 A)`.** -/
def ΦvtxIso (A : SObj CofSp 1) :
    (Φ p).obj (Truncated.HomotopyCategory₂.mk (StableAdams.AlgebraicPermutativeCategories.PicardCore.vtx p A)) ≅
      (cofLocW p).Q.obj ((fib1 (C := CofSp)).obj A) :=
  eqToIso (congrArg (fun z => (StableAdams.SmashingLocalization.HoLL.lamEquiv (cofLocW p)).inverse.obj
      (Truncated.HomotopyCategory₂.mk z)) (gF_vtx p A)) ≪≫
    eqToIso (congrArg (StableAdams.SmashingLocalization.HoLL.lamEquiv (cofLocW p)).inverse.obj
      (StableAdams.SmashingLocalization.HoLL.lam_obj_Q (cofLocW p) _).symm) ≪≫
    ((StableAdams.SmashingLocalization.HoLL.lamEquiv (cofLocW p)).unitIso.app _).symm

/-! ### The image of the actual unit -/

open StableAdams.PicardFundamentalGroup in
/-- **The actual unit is isomorphic to the vertex of the unit family** in `h₂F`. -/
theorem unitImage {uU : InvertibleComponents.vertex (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) uU) :
    Nonempty (vF (Pp p) (hmP p) (coreVertex (Pp p) (hmP p) uU) ≅
      Truncated.HomotopyCategory₂.mk (StableAdams.AlgebraicPermutativeCategories.PicardCore.vtx p StableAdams.AlgebraicPermutativeCategories.PicardCore.unitFam)) := by
  let := (hmP p).1.1
  have : (StableAdams.SectionedFibrationClassification.RelNerve.RN (specY (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p))).Quasicategory :=
    quasicategory_of_innerFibration (Pp p)
  have := fibQn (Pp p) (hmP p) 0
  obtain ⟨T₀, hT₀⟩ := (hmP p).2 0
  obtain ⟨z₀, εu, hz₀, hεb, hεu⟩ := unit_edge (Pp p) (hmP p) hU
  -- the actual transport-cylinder edge of the empty family
  let v0 := StableAdams.AlgebraicPermutativeCategories.PicardCore.lvn p 0 StableAdams.AlgebraicPermutativeCategories.PicardCore.emptyFam
  let c := StableAdams.AlgebraicPermutativeCategories.PicardCore.cylE (Y := specY (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p))
    StableAdams.AlgebraicPermutativeCategories.PicardCore.unit0 v0
  let x0 := StableAdams.AlgebraicPermutativeCategories.PicardCore.fv (Y := specY (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p)) 0 v0
  let y1 := StableAdams.AlgebraicPermutativeCategories.PicardCore.vtx p StableAdams.AlgebraicPermutativeCategories.PicardCore.unitFam
  have hsrc : (StableAdams.SectionedFibrationClassification.RelNerve.RN (specY (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p))).δ 1 (SSet.yonedaEquiv c) = x0.1 := by
    rw [Core.face_of_map, StableAdams.AlgebraicPermutativeCategories.PicardCore.cylE_src, Equiv.apply_symm_apply,
      StableAdams.AlgebraicPermutativeCategories.PicardCore.fv_val]
  have htgt : (StableAdams.SectionedFibrationClassification.RelNerve.RN (specY (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p))).δ 0 (SSet.yonedaEquiv c) = y1.1 := by
    rw [Core.face_of_map, StableAdams.AlgebraicPermutativeCategories.PicardCore.cylE_tgt, Equiv.apply_symm_apply,
      StableAdams.AlgebraicPermutativeCategories.PicardCore.map_lvn]
    exact (StableAdams.AlgebraicPermutativeCategories.PicardCore.fv_val (Y := specY (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p)) 1 _).symm
  let cE : (StableAdams.SectionedFibrationClassification.RelNerve.RN (specY (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p))).Edge x0.1 y1.1 :=
    SSet.Edge.mk (SSet.yonedaEquiv c) hsrc htgt
  have hcC : IsCoCartesian (Pp p) (SSet.yonedaEquiv.symm cE.edge) := by
    change IsCoCartesian _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv c))
    rw [Equiv.symm_apply_apply]
    exact StableAdams.AlgebraicPermutativeCategories.PicardCore.cylE_coCart _ _
  have hcb : (Pp p).app _ cE.edge = bE (zeroM 0 1) := by
    change (Pp p).app _ (SSet.yonedaEquiv c) = _
    rw [← ye_comp_app, StableAdams.AlgebraicPermutativeCategories.PicardCore.cylE_proj, Equiv.apply_symm_apply]
    exact congrArg (fun f => ComposableArrows.mk₁ (AsSmall.up.map f : CoCart.pt.{1} 0 ⟶ CoCart.pt 1))
      (zero_from _)
  -- compare the two coCartesian edges over `⟨0⟩ → ⟨1⟩`
  obtain ⟨γ₀⟩ := segal_zero_iso (Pp p) T₀ hT₀ (fvx (Pp p) (CoCart.vtx 0) z₀ hz₀) x0
  obtain ⟨ζ₀, hζ₀b, hζ₀⟩ := edge_of_fibIso (Pp p) (CoCart.vtx 0) γ₀
  obtain ⟨b₀, hb₀b, -, hb₀⟩ := exists_tri_coCart (Pp p) ζ₀ cE (bT (𝟙 _) (zeroM 0 1))
    (by rw [bT_δ2, bE_id]; exact hζ₀b.symm) (by rw [bT_δ0, hcb]) hζ₀ hcC
  rw [bT_δ1, id_comp'] at hb₀b
  exact same_base_iso (Pp p) (CoCart.vtx 1)
    (y := (coreIncl (S := InvertibleFiberCore.invertibleFull (Pp p) (hmP p))).app _ (coreVertex (Pp p) (hmP p) uU))
    (y' := y1) εu b₀ hεu hb₀ (hεb.trans hb₀b.symm)

/-- The unit object of `HP p`, in the localization. -/
abbrev unitHP : (cofLocW p).Localization := (cofLocW p).Q.obj (𝟙_ CofSp)

lemma unitHP_eq : (𝟙_ (HP p) : (cofLocW p).Localization) = unitHP p := rfl

/-- **The specified original-unit image isomorphism** `Φ (vF (coreVertex uU)) ≅ 𝟙_ (HP p)`. -/
def unitImageIso {uU : InvertibleComponents.vertex (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) uU) :
    (Φ p).obj (StableAdams.PicardFundamentalGroup.vF (Pp p) (hmP p) (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU)) ≅
      (𝟙_ (HP p) : (cofLocW p).Localization) :=
  (Φ p).mapIso (Classical.choice (unitImage p hU)) ≪≫ ΦvtxIso p StableAdams.AlgebraicPermutativeCategories.PicardCore.unitFam

/-! ### The coordinate -/

variable [Fact p.Prime]

section Coord

variable {X : h2 (InvertibleFiberCore.presentationFibre (Pp p))}

/-- `Φ` on endomorphisms, a monoid isomorphism. -/
def ΦEnd (X : h2 (InvertibleFiberCore.presentationFibre (Pp p))) : End X ≃* End ((Φ p).obj X) :=
  MulEquiv.ofBijective ((Φ p).mapEnd X)
    ⟨fun _ _ h => End.ext ((Φ p).map_injective (congrArg End.asHom h)),
      fun g => by
        obtain ⟨f, hf⟩ := (Φ p).map_surjective g.asHom
        exact ⟨.of f, End.ext hf⟩⟩

/-- **The coordinate through any image isomorphism** `ι : Φ X ≅ 𝟙_ (HP p)`. -/
def coordWith (ι : (Φ p).obj X ≅ (𝟙_ (HP p) : (cofLocW p).Localization)) : End X ≃* StableAdams.ArithmeticFractureSquare.PLocal.R p :=
  (ΦEnd p X).trans ((ι.conj).trans (StableAdams.LocalSphereUnitEndomorphism.unitEndMulEquiv p))

theorem coordWith_apply (ι : (Φ p).obj X ≅ (𝟙_ (HP p) : (cofLocW p).Localization)) (f : End X) :
    coordWith p ι f =
      StableAdams.LocalSphereUnitEndomorphism.unitEndEquiv p (.of (ι.inv ≫ (Φ p).map f.asHom ≫ ι.hom)) := rfl

private theorem conj_change {C : Type*} [Category C] {Y Z : C} (ι ι' : Y ≅ Z) (m : Y ⟶ Y) :
    ι'.inv ≫ m ≫ ι'.hom = (ι'.inv ≫ ι.hom) ≫ (ι.inv ≫ m ≫ ι.hom) ≫ (ι.inv ≫ ι'.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem conj_unit {C : Type*} [Category C] {Y Z : C} (ι ι' : Y ≅ Z) :
    (ι'.inv ≫ ι.hom) ≫ (ι.inv ≫ ι'.hom) = 𝟙 Z := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

/-- **The coordinate does not depend on the image isomorphism**, because `End (𝟙_ (HP p))` is
commutative. -/
theorem coordWith_eq (ι ι' : (Φ p).obj X ≅ (𝟙_ (HP p) : (cofLocW p).Localization)) :
    coordWith p ι = coordWith p ι' := by
  refine MulEquiv.ext fun f => ?_
  rw [coordWith_apply, coordWith_apply]
  let U := StableAdams.LocalSphereUnitEndomorphism.unitEndEquiv p
  let a : (𝟙_ (HP p) : (cofLocW p).Localization) ⟶ 𝟙_ (HP p) := ι'.inv ≫ ι.hom
  let b : (𝟙_ (HP p) : (cofLocW p).Localization) ⟶ 𝟙_ (HP p) := ι.inv ≫ ι'.hom
  let g : (𝟙_ (HP p) : (cofLocW p).Localization) ⟶ 𝟙_ (HP p) := ι.inv ≫ (Φ p).map f.asHom ≫ ι.hom
  have hc (x y : (𝟙_ (HP p) : (cofLocW p).Localization) ⟶ 𝟙_ (HP p)) :
      U (.of (x ≫ y)) = U (.of x) * U (.of y) :=
    StableAdams.LocalSphereUnitEndomorphism.unitEndEquiv_comp p (.of x) (.of y)
  have hg : ι'.inv ≫ (Φ p).map f.asHom ≫ ι'.hom = a ≫ g ≫ b := conj_change ι ι' _
  have hab : a ≫ b = 𝟙 _ := conj_unit ι ι'
  have e1 : U (.of (ι'.inv ≫ (Φ p).map f.asHom ≫ ι'.hom)) = U (.of (a ≫ g ≫ b)) :=
    congrArg (fun m => U (.of m)) hg
  have e5 : U (.of (a ≫ b)) = 1 :=
    (congrArg (fun m => U (.of m)) hab).trans (StableAdams.LocalSphereUnitEndomorphism.unitEndEquiv_id p)
  exact (e1.trans ((hc a (g ≫ b)).trans ((congrArg (U (.of a) * ·) (hc g b)).trans
    ((mul_left_comm _ _ _).trans ((congrArg (U (.of g) * ·) ((hc a b).symm.trans e5)).trans
      (mul_one _)))))).symm

end Coord

/-- **The coordinate of the actual original unit**: `End (vF (coreVertex uU)) ≃* Z_(p)`. -/
def origUnitEndCoord {uU : InvertibleComponents.vertex (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) uU) :
    End (StableAdams.PicardFundamentalGroup.vF (Pp p) (hmP p) (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU)) ≃*
      StableAdams.ArithmeticFractureSquare.PLocal.R p :=
  coordWith p (unitImageIso p hU)

/-- The coordinate of the unit is the coordinate through any image isomorphism: it does not depend
on the isomorphism chosen in `unitImageIso`. -/
theorem origUnitEndCoord_eq_coordWith {uU : InvertibleComponents.vertex (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) uU)
    (ι : (Φ p).obj (StableAdams.PicardFundamentalGroup.vF (Pp p) (hmP p) (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU)) ≅
      (𝟙_ (HP p) : (cofLocW p).Localization)) :
    origUnitEndCoord p hU = coordWith p ι :=
  coordWith_eq p _ _

/-- **The automorphism coordinate** `Aut (vF (coreVertex uU)) ≃* Z_(p)ˣ`. -/
def origUnitAutCoord {uU : InvertibleComponents.vertex (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) uU) :
    Aut (StableAdams.PicardFundamentalGroup.vF (Pp p) (hmP p) (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU)) ≃*
      (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  (Aut.unitsEndEquivAut _).symm.trans (Units.mapEquiv (origUnitEndCoord p hU))

theorem origUnitAutCoord_val {uU : InvertibleComponents.vertex (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) uU)
    (a : Aut (StableAdams.PicardFundamentalGroup.vF (Pp p) (hmP p) (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU))) :
    (origUnitAutCoord p hU a : StableAdams.ArithmeticFractureSquare.PLocal.R p) = origUnitEndCoord p hU (.of a.asIso.hom) := rfl

/-- **The loop coordinate** of the actual original core at the actual unit:
`π₀ (LMap x x) ≃* Z_(p)ˣ`, through the `unitLoopCoordinate`. -/
def origUnitLoopCoord {uU : InvertibleComponents.vertex (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) uU) :
    (Core.LMap (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU)
      (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU)).π₀ ≃* (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  (StableAdams.PicardFundamentalGroup.unitLoopCoordinate (Pp p) (hmP p) _).trans (origUnitAutCoord p hU)

/-- **The positive edge goes to its own transported endomorphism.** -/
theorem origUnitLoopCoord_mk {uU : InvertibleComponents.vertex (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (StableAdams.PicardFundamentalGroup.qP (Pp p) (hmP p)) uU)
    (σ : (Core.LMap (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU)
      (StableAdams.PicardFundamentalGroup.coreVertex (Pp p) (hmP p) uU)) _⦋0⦌) :
    (origUnitLoopCoord p hU (π₀.mk σ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) =
      StableAdams.LocalSphereUnitEndomorphism.unitEndEquiv p (.of ((unitImageIso p hU).inv ≫
        (Φ p).map (cls (StableAdams.PicardFundamentalGroup.loopEdgeX
          (StableAdams.PicardFundamentalGroup.coreIncl (S := InvertibleFiberCore.invertibleFull (Pp p) (hmP p))) _ σ)) ≫
        (unitImageIso p hU).hom)) := by
  change (origUnitAutCoord p hU (StableAdams.PicardFundamentalGroup.unitLoopCoordinate (Pp p) (hmP p) _ (π₀.mk σ)) :
    StableAdams.ArithmeticFractureSquare.PLocal.R p) = _
  rw [origUnitAutCoord_val, origUnitEndCoord, coordWith_apply,
    StableAdams.PicardFundamentalGroup.unitLoopCoordinate_mk_hom]

end StableAdams.PicardCoreUnitCoordinate
