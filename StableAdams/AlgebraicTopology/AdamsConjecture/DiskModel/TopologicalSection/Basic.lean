module

public import StableAdams.Topology.CWComplex.Classical.MapToKification
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NerveHomeomorph
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RealizationRowCospan
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The topological sections of `κ₂` against the realized rigid May models

* `singKifyMap Y : Sing (kY) ⟶ Sing Y`, Sing of the identity of the compact-test `k`-ification, is an isomorphism
  (`isIso_singKifyMap`): simplices are maps out of compact Hausdorff simplices, which lift to `kY`.
* `mayLeg Z : diag Sing Z ⟶ Sing (Q Z)`, the adjoint of `qZ`, is a weak equivalence when `qZ` is a weak homotopy
  equivalence (`weq_mayLeg`).
* **The topological `GL(𝒟)` sections** `Sing |rigN_{GL(𝒟)}(J, S)^{an}|` (the target of `κ₂` and of `tauTop`) are
  isomorphic to `Sing Q` of the internal nerve of the realized rigid action category `|O_J|_{up S} ⋊ GL_J(ℂ)`
  (`topGLMayIso`, through the analytic rigid realization leg `realizedDGL_rigidRealLeg`), and receive a
  weak equivalence from its singular nerve `diag Sing N` (`glMayToTop`, `weq_glMayToTop`, from
  `actionBar_comparison`).
* `enNerve`: the internal nerve of the realized rigid action category of `(𝒟¹, N)`.

These identifications are sectionwise, at each grade `I` and support `S`. They identify the analytic `𝒟`-models;
the comparison of `𝒟^{top}` with the compactification `𝕊` (zigzags 3–5 of the paper) is not part
of this file.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Generic -/

/-- `Sing` of the identity `kY → Y`. -/
abbrev singKifyMap (Y : TopCat.{0}) : TopCat.toSSet.obj (TopCat.of (kify.{0} Y)) ⟶ TopCat.toSSet.obj Y :=
  TopCat.toSSet.map (TopCat.ofHom kifyId.{0})

/-- **`Sing (kY) ⟶ Sing Y` is an isomorphism.** -/
theorem isIso_singKifyMap (Y : TopCat.{0}) : IsIso (singKifyMap Y) := by
  have : ∀ k, IsIso ((singKifyMap Y).app k) := fun k => by
    have : CompactSpace (Convexity.StdSimplex ℝ (Fin (k.unop.len + 1))) := inferInstance
    have : WeaklyLocallyCompactSpace (Convexity.StdSimplex ℝ (Fin (k.unop.len + 1))) :=
      ⟨fun _ => ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
    have := isGeneratedBy_of_locallyCompact.{0} (Convexity.StdSimplex ℝ (Fin (k.unop.len + 1)))
    rw [isIso_iff_bijective]
    have hb := StableAdams.ArithmeticFractureSquare.CWHEP.bijective_kifyId_comp_of_isGeneratedBy.{0} (Y := Y)
      (W := Convexity.StdSimplex ℝ (Fin (k.unop.len + 1)))
    have e : ⇑((singKifyMap Y).app k) = (Y.toSSetObjEquiv k).symm ∘
        (fun f : C(Convexity.StdSimplex ℝ (Fin (k.unop.len + 1)), kify.{0} Y) => (kifyId.{0}).comp f) ∘
          (TopCat.of (kify.{0} Y)).toSSetObjEquiv k := rfl
    rw [e]
    exact (Equiv.bijective _).comp (hb.comp (Equiv.bijective _))
  exact NatIso.isIso_of_isIso_app _

/-- `Sing (kY) ≅ Sing Y`. -/
def singKifyIso (Y : TopCat.{0}) : TopCat.toSSet.obj (TopCat.of (kify.{0} Y)) ≅ TopCat.toSSet.obj Y :=
  haveI := isIso_singKifyMap Y
  asIso (singKifyMap Y)

/-- The adjoint of `qZ`: `diag Sing Z ⟶ Sing (Q Z)`. -/
abbrev mayLeg (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) :
    diag.obj (StableAdams.SimplicialSpaceRealization.singBis Z) ⟶ TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z)) :=
  sSetTopAdj.unit.app (diag.obj (StableAdams.SimplicialSpaceRealization.singBis Z)) ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.qZ Z))

/-- **`mayLeg` is a weak equivalence** when `qZ` is a weak homotopy equivalence. -/
theorem weq_mayLeg (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) (h : IsWeakHomotopyEquivalence (StableAdams.SimplicialSpaceRealization.qZ Z)) :
    SSetW.IsWeakEquivalence (mayLeg Z) :=
  (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit _).comp (sing_weq (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.qZ Z)) h)

/-! ### The topological `GL(𝒟)` sections -/

/-- The internal nerve of the realized rigid action category `|O_J|_{up S} ⋊ GL_J(ℂ)` of `(𝒟, GL)`. -/
abbrev glNerve (n : ℕ) (I : Vec n) (S : RS n) :=
  (realActS dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels
    (up (nz S.carrier)) (whY_realizedDGL n _) (whM_realizedDGL n _)).actionCat.internalNerve

/-- **The topological `GL(𝒟)` section is `Sing Q` of the realized rigid action nerve.** -/
def topGLMayIso (n : ℕ) (I : Vec n) (S : RS n) :
    (WtopGL n I).obj S ≅ TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q (glNerve n I S))) :=
  (singKifyIso (realAn (rigN fixedDGL (vecI I) (nz S.carrier)))).symm ≪≫
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo (realizedDGL_rigidRealLeg (vecI I) (nz S.carrier)))

/-- **The realized rigid May action nerve maps into the topological `GL(𝒟)` section.** -/
def glMayToTop (n : ℕ) (I : Vec n) (S : RS n) :
    diag.obj (StableAdams.SimplicialSpaceRealization.singBis (glNerve n I S)) ⟶ (WtopGL n I).obj S :=
  mayLeg (glNerve n I S) ≫ (topGLMayIso n I S).inv

/-- **It is a weak equivalence.** -/
theorem weq_glMayToTop (n : ℕ) (I : Vec n) (S : RS n) : SSetW.IsWeakEquivalence (glMayToTop n I S) :=
  (weq_mayLeg _ (realizedDGL_r16_zigzag (vecI I) (nz S.carrier)).2.1).comp
    (SSetW.isWeakEquivalence_of_isIso _)

/-! ### The topological normalizer sections of `𝒟¹` -/

/-- The internal nerve of the realized rigid action category of `(𝒟¹, N)`. -/
abbrev enNerve (n : ℕ) (I : Vec n) (S : RS n) :=
  (realActS enBlock enGroupConds (vecI I) (fun _ _ => realizedEN_vui _) realizedEN_pointedLabels
    (up (nz S.carrier)) (whY_realizedEN n _) (whM_realizedEN n _)).actionCat.internalNerve

end StableAdams.ArithmeticFractureSquare.ModP.Et
