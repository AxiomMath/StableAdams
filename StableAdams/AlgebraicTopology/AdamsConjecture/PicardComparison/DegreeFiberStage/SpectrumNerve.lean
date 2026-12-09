module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnaryFiberLocalization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.FiberOverTriangle
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp)
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev CofDiagram := pushCat.{0, 1} CofSp

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X) (k : ℕ)

private def unlocalizedMaySection :
    nerve (simplexCategoryOf (mayOperatorBar X)) ⟶ RN (NF CofDiagram) :=
  laxSec (mayOperatorBarLaxCone X h) ≫ relNerveAlong (firstTag (mayOperatorBarTag X)) (NF CofDiagram)

private theorem unlocalizedMaySection_over :
    unlocalizedMaySection X h ≫ proj (NF CofDiagram) = nerveMap (firstTag (mayOperatorBarTag X)) := by
  rw [unlocalizedMaySection, Category.assoc, relNerveAlong_over, ← Category.assoc]
  exact (congrArg (· ≫ nerveMap (firstTag (mayOperatorBarTag X)))
    (laxSec_proj (mayOperatorBarLaxCone X h))).trans (Category.id_comp _)

private theorem rawRankSection_over :
    (selfEqRankBarSubdivisionChain X k ≫ unlocalizedMaySection X h) ≫ proj (NF CofDiagram) =
      RelNerve.toPt _ ≫ RelNerve.pt (CoCart.pt 1) := by
  rw [Category.assoc, unlocalizedMaySection_over]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun c => ?_)
  exact selfEqRankBarChain_constantTag X k c

/-- The actual rank subdivision lands simplicially in the unlocalized
ordinary fibre of the May lax section. -/
def nativeMayRawRankFibre :
    nerve (simplexCategoryOf (selfEqRankSing X k)) ⟶ nerve (SObj CofSp 1) :=
  (fiber_isPullback (Y := NF CofDiagram) (CoCart.pt 1)).lift
    (selfEqRankBarSubdivisionChain X k ≫ unlocalizedMaySection X h)
    (RelNerve.toPt _) (rawRankSection_over X h k)

private theorem nativeMayRawRankFibre_incl :
    nativeMayRawRankFibre X h k ≫ fiberIncl (NF CofDiagram) (CoCart.pt 1) =
      selfEqRankBarSubdivisionChain X k ≫ unlocalizedMaySection X h :=
  (fiber_isPullback (Y := NF CofDiagram) (CoCart.pt 1)).lift_fst _ _ _

set_option maxHeartbeats 900000 in
/-- The pullback description reads the same strict fibre chain as the
constant-tag description of the actual May simplex. -/
theorem nativeMayRawRankFibre_app {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n) :
    (nativeMayRawRankFibre X h k).app (op ⦋n⦌) c =
      nativeMayFibreChain X h (selfEqRankBarChain X k c) (selfEqRankBarChain_constantTag X k c) := by
  let z := (nativeMayRawRankFibre X h k).app (op ⦋n⦌) c
  let chain := selfEqRankBarChain X k c
  let T := firstTag (mayOperatorBarTag X)
  let L := mayOperatorBarLaxCone X h
  have hf : fiberSimp (NF CofDiagram) (CoCart.pt 1) z = relNerveAlongSimp T (NF CofDiagram) (laxSimp L chain) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (nativeMayRawRankFibre_incl X h k) (op ⦋n⦌)) c
  apply eq_of_heq
  exact (heq_of_eq (topv_fiberSimp' (Y := NF CofDiagram) (c := CoCart.pt 1) (q := n) z).symm).trans
    ((topv_heq hf).trans (nativeMayFibreChain_heq_top X h chain (selfEqRankBarChain_constantTag X k c)))

/-- The ordinary raw endpoint for cotensor rectification of the actual
rank bar, with the retained unary fibre tensor. -/
def nativeMayRawRankOrdinary :
    nerve (simplexCategoryOf (selfEqRankSing X k)) ⟶ nerve NativeCofSpectrum :=
  nativeMayRawRankFibre X h k ≫ LocalizedFunctorJHomotopy.nerveF (fib1 (C := CofSp))

theorem nativeMayRawRankOrdinary_app {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n) :
    (nativeMayRawRankOrdinary X h k).app (op ⦋n⦌) c =
      nativeMayFibreChain X h (selfEqRankBarChain X k c) (selfEqRankBarChain_constantTag X k c) ⋙
        fib1 (C := CofSp) :=
  congrArg (· ⋙ fib1 (C := CofSp)) (nativeMayRawRankFibre_app X h k c)

set_option maxHeartbeats 900000 in
/-- Localizing the ordinary rank fibre recovers the actual May simplicial
map into the ambient localized sum diagram. -/
theorem nativeMayRawRankFibre_localized (p : ℕ) :
    nativeMayRawRankFibre X h k ≫
      (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1) ≫
      fiberIncl (specY (WJp p)) (CoCart.pt 1) =
    selfEqRankBarSubdivisionChain X k ≫ (mayOperatorBarSpectrumOverBase X p h).left := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun c => ?_)
  obtain ⟨⟨n⟩⟩ := U
  let ell := (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1)
  let incl := fiberIncl (specY (WJp p)) (CoCart.pt 1)
  change (ell ≫ incl).app (op ⦋n⦌) ((nativeMayRawRankFibre X h k).app (op ⦋n⦌) c) =
    (mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) (selfEqRankBarChain X k c)
  exact (congrArg ((ell ≫ incl).app (op ⦋n⦌)) (nativeMayRawRankFibre_app X h k c)).trans
    (nativeMaylocalizedFiber_image_fibreChain X p h _ (selfEqRankBarChain_constantTag X k c)).symm

theorem nativeMayRawRankOrdinary_localization (p : ℕ) :
    nativeMayRawRankFibre X h k ≫
      (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1) ≫
      nativeMayUnaryCentralLocalization p =
    nativeMayRawRankOrdinary X h k ≫ nativeCentralUnreflectedLocalization p :=
  (congrArg (nativeMayRawRankFibre X h k ≫ ·) (nativeMayUnaryCentralLocalization_source p)).trans
    (Category.assoc _ _ _).symm

/-- The free spectrum on the rank-k cofibrant cotensor in degree q. -/
abbrev nativeMayRankCotensor (q : ℕ) : CofSp :=
  asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) k))

set_option maxHeartbeats 1200000 in
/-- The raw endpoint retains the ordered singleton tensor of the actual
positive-rank cotensor at every vertex. -/
theorem nativeMayRawRankOrdinary_obj {m n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n)
    (i : Fin (n + 1)) :
    ((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋n⦌) c).obj i =
      (show CofSp from nativeMayRankCotensor X (m + 1) (c.obj i).objDown.1.unop.len ⊗ 𝟙_ CofSp) := by
  let s := (c.obj i).objDown.2
  let θ := (c.map (𝟙 i)).down.hom.unop
  let e := selfEqRankBarSimplex_tagAt X (m + 1) s (θ.toOrderHom 0)
  let j := Fin.cast (congrArg (fun b : CoCart.FinS.{1} => (ULift.down b).n) e.symm) (0 : Fin 1)
  obtain H := selfEqRankFibreChain_map X h c (selfEqRankBarChain_constantTag X (m + 1) c) (𝟙 i) j
  have source := congrArg (fun a : Arrow CofSp => a.left) (eq_of_heq H)
  exact (congrArg (fun F => F.obj i) (nativeMayRawRankOrdinary_app X h (m + 1) c)).trans source

/-- The right unitor is the specified chart from the singleton endpoint
object to the free cotensor spectrum used for evaluation. -/
def nativeMayRawRankOrdinary_cotensorIso {m n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n)
    (i : Fin (n + 1)) :
    ((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋n⦌) c).obj i ≅
      nativeMayRankCotensor X (m + 1) (c.obj i).objDown.1.unop.len :=
  eqToIso (nativeMayRawRankOrdinary_obj X h c i) ≪≫
    ρ_ (nativeMayRankCotensor X (m + 1) (c.obj i).objDown.1.unop.len)

private theorem arrow_post_eqToHom {C : Type*} [Category C] {A B B' : C}
    (f : A ⟶ B) (e : B = B') : Arrow.mk (f ≫ eqToHom e) = Arrow.mk f := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

private theorem arrow_cotensorTarget {A : CofSp} {m q r : ℕ}
    (e : m + 1 = r) (f : A ⟶ nativeMayRankCotensor X (m + 1) q) :
    Arrow.mk (f ≫ eqToHom (congrArg (fun a => nativeMayRankCotensor X a q) e) ≫
      (powerSlotSpectrumCotensorIso X q r).inv ≫ (ρ_ (powerSlotSpectrum X q r)).inv) =
      Arrow.mk (f ≫ (ρ_ (nativeMayRankCotensor X (m + 1) q)).inv) := by
  subst r
  change Arrow.mk (f ≫ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ (nativeMayRankCotensor X (m + 1) q)).inv) = _
  rw [Category.id_comp, Category.id_comp]

private theorem arrow_cotensorSingletonTarget {A : CofSp} {m q n : ℕ}
    (rank : Fin n → ℕ) (j : Fin n) (e : m + 1 = rank j)
    (f : A ⟶ nativeMayRankCotensor X (m + 1) q) :
    Arrow.mk (f ≫ eqToHom (congrArg (fun a => nativeMayRankCotensor X a q) e) ≫
      (powerSlotSpectrumCotensorIso X q (rank j)).inv ≫
      (sgl (fun i => powerSlotSpectrum X q (rank i)) j).inv) =
      Arrow.mk (f ≫ (ρ_ (nativeMayRankCotensor X (m + 1) q)).inv) := by
  let slot := fun i => powerSlotSpectrum X q (rank i)
  let b := eqToHom (congrArg (fun a => nativeMayRankCotensor X a q) e)
  let g := (powerSlotSpectrumCotensorIso X q (rank j)).inv
  let r := (ρ_ (slot j)).inv
  let cast := eqToHom (congrArg (tensorFam slot) (fib_succ j)).symm
  change Arrow.mk (f ≫ b ≫ g ≫ r ≫ cast) = _
  have w : f ≫ b ≫ g ≫ r ≫ cast = (f ≫ b ≫ g ≫ r) ≫ cast := by simp only [Category.assoc]
  exact (congrArg Arrow.mk w).trans ((arrow_post_eqToHom _ _).trans (arrow_cotensorTarget X e f))

set_option maxHeartbeats 1800000 in
/-- The actual ordinary arrow in every degree is the labelled power
operator followed by the inverse right unitor at the target. -/
theorem nativeMayRawRankOrdinary_arrow {m n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n)
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    let θ := (c.map f).down.hom.unop
    let g := selfEqRankFamily X (m + 1) (c.obj i).objDown.2 (θ.toOrderHom 0)
    Arrow.mk (((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋n⦌) c).map f) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X θ [m + 1] g ≫
        (ρ_ (nativeMayRankCotensor X (m + 1) (c.obj j).objDown.1.unop.len)).inv) := by
  let θ := (c.map f).down.hom.unop
  let s := (c.obj i).objDown.2
  let bar := selfEqRankBarSimplex X (m + 1) s
  let g := selfEqRankFamily X (m + 1) s (θ.toOrderHom 0)
  let chain := selfEqRankBarChain X (m + 1) c
  let hb := selfEqRankBarChain_constantTag X (m + 1) c
  let e := selfEqRankBarSimplex_tagAt X (m + 1) s (θ.toOrderHom 0)
  let l := Fin.cast (congrArg (fun b : CoCart.FinS.{1} => (ULift.down b).n) e.symm) (0 : Fin 1)
  let rank := fun t : Fin (ULift.down (mayOperatorBarTagAt X bar (θ.toOrderHom 0))).n =>
    (mayOperatorBarGrade X ((mayOperatorBar X).map θ.op bar)).1 t.succ
  let grade := mayOperatorBarFaceGrade_unary X θ bar (mayOperatorBarSkip_of_constantTag X chain hb f)
    l (m + 1) (selfEqRankBarSimplex_grade X (m + 1) s)
  let P := maySingularPowerOperatorOfSimplex X θ [m + 1] g
  have hc := congrArg (fun F => Arrow.mk (F.map f)) (nativeMayRawRankOrdinary_app X h (m + 1) c)
  have ha := eq_of_heq (selfEqRankFibreChain_map X h c hb f l)
  exact hc.trans (ha.trans (arrow_cotensorSingletonTarget X rank l grade P))

private theorem arrow_cotensorChart_square {C : Type*} [Category C] [MonoidalCategory C]
    {A B P Q : C} (a : A = P ⊗ 𝟙_ C) (b : B = Q ⊗ 𝟙_ C) (f : A ⟶ B) (g : (P ⊗ 𝟙_ C) ⟶ Q)
    (w : Arrow.mk f = Arrow.mk (g ≫ (ρ_ Q).inv)) :
    f ≫ (eqToIso b ≪≫ ρ_ Q).hom = eqToHom a ≫ g := by
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp w
  have hf : f = eqToHom a ≫ (g ≫ (ρ_ Q).inv) ≫ eqToHom b.symm := h
  change f ≫ eqToHom b ≫ (ρ_ Q).hom = _
  rw [hf]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 1200000 in
/-- Evaluation in the specified target chart reads exactly the power
operator on the retained singleton tensor in the source. -/
theorem nativeMayRawRankOrdinary_cotensorSquare {m n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n)
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    let θ := (c.map f).down.hom.unop
    let g := selfEqRankFamily X (m + 1) (c.obj i).objDown.2 (θ.toOrderHom 0)
    ((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋n⦌) c).map f ≫
      (nativeMayRawRankOrdinary_cotensorIso X h c j).hom =
    eqToHom (nativeMayRawRankOrdinary_obj X h c i) ≫ maySingularPowerOperatorOfSimplex X θ [m + 1] g :=
  arrow_cotensorChart_square (C := CofSp) (nativeMayRawRankOrdinary_obj X h c i)
    (nativeMayRawRankOrdinary_obj X h c j) _ _ (nativeMayRawRankOrdinary_arrow X h c f)

end StableAdams.EvenPicardSpectrum.MayRectification
