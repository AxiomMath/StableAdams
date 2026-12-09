module

public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
public import StableAdams.Algebra.Homology.EilenbergZilber.AlexanderWhitneyShuffle
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational homology of singular bars from their nerve levels

For a map `f : X ⟶ Y` of bisimplicial sets (outer index the nerve degree, inner index the singular
degree), if every inner map `X_p ⟶ Y_p` induces a quasi-isomorphism of rational simplicial chains,
so does the diagonal. Applied to the singular nerves of continuous internal categories: a continuous
internal functor whose level maps induce rational singular homology isomorphisms induces a rational
homology isomorphism of the selected singular bars `singNerve`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite StableAdams.SectionedFibrationClassification
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

/-- A bisimplicial set, outer index first. -/
abbrev BisimpSet := SimplexCategoryᵒᵖ ⥤ SSet.{0}

/-- The diagonal simplicial set, as in the construction of `singNerve`. -/
abbrev diagSSet (X : BisimpSet) : SSet.{0} :=
  (𝟭 SimplexCategoryᵒᵖ).prod' (𝟭 SimplexCategoryᵒᵖ) ⋙ Functor.uncurry.obj X

/-- The diagonal of a map of bisimplicial sets. -/
abbrev diagSSetMap {X Y : BisimpSet} (f : X ⟶ Y) : diagSSet X ⟶ diagSSet Y :=
  Functor.whiskerLeft _ (Functor.uncurry.map f)

/-- Rational linearization of a bisimplicial set. -/
abbrev linBisimp (X : BisimpSet) : BisimplicialObject (ModuleCat.{0} ℚ) :=
  X ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj ratCoeff)

/-- Rational linearization of a map of bisimplicial sets. -/
abbrev linBisimpMap {X Y : BisimpSet} (f : X ⟶ Y) : linBisimp X ⟶ linBisimp Y :=
  Functor.whiskerRight f _

/-- The diagonal of the linearization is the linearization of the diagonal. -/
def diagLinIso (X : BisimpSet) :
    diag.obj (linBisimp X) ≅ diagSSet X ⋙ sigmaConst.obj ratCoeff :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {Δ Δ'} θ => by
    erw [Category.comp_id, Category.id_comp]
    change (sigmaConst.obj ratCoeff).map ((X.map θ).app Δ) ≫
        (sigmaConst.obj ratCoeff).map ((X.obj Δ').map θ) =
      (sigmaConst.obj ratCoeff).map ((X.map θ).app Δ ≫ (X.obj Δ').map θ)
    rw [Functor.map_comp])

/-- The chain-level comparison of `F₂` of the linearization with the simplicial chains of the
diagonal. -/
def chainLinIso (X : BisimpSet) :
    F₂.obj (linBisimp X) ≅ (diagSSet X).chainComplex ratCoeff :=
  (alternatingFaceMapComplex _).mapIso (diagLinIso X)

def chainLinArrowIso {X Y : BisimpSet} (f : X ⟶ Y) :
    Arrow.mk (F₂.map (linBisimpMap f)) ≅ Arrow.mk (SSet.chainComplexMap (diagSSetMap f) ratCoeff) :=
  Arrow.isoMk (chainLinIso X) (chainLinIso Y) (by
    ext n : 1
    simp only [Arrow.mk_hom, HomologicalComplex.comp_f, chainLinIso, Functor.mapIso_hom,
      alternatingFaceMapComplex_map_f, diagLinIso]
    erw [Category.comp_id, Category.id_comp]
    rfl)

/-- **Diagonal comparison for bisimplicial sets, rationally.** -/
theorem quasiIso_diagSSetMap {X Y : BisimpSet} (f : X ⟶ Y)
    (h : ∀ p, QuasiIso (SSet.chainComplexMap (f.app (op ⦋p⦌)) ratCoeff)) :
    QuasiIso (SSet.chainComplexMap (diagSSetMap f) ratCoeff) := by
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (chainLinArrowIso f)).mp ?_
  exact quasiIso_diag_of_columns _ fun p => h p

theorem isIso_homologyMap_diagSSetMap {X Y : BisimpSet} (f : X ⟶ Y)
    (h : ∀ p, QuasiIso (SSet.chainComplexMap (f.app (op ⦋p⦌)) ratCoeff)) (n : ℕ) :
    IsIso (SSet.homologyMap (diagSSetMap f) ratCoeff n) := by
  have := quasiIso_diagSSetMap f h
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance

/-! ### Singular bars of continuous internal categories -/

theorem singNerve_eq_diag (A : ContArrowCat.{0}) : A.singNerve = diagSSet A.singBisimplicial := rfl

theorem singNerveMap_eq_diag {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) :
    Φ.singNerveMap = diagSSetMap (Functor.whiskerRight Φ.nerveMap TopCat.toSSet) := rfl

/-- **Level comparison for singular bars.** If every level map `N_p A → N_p B` of a continuous
internal functor induces a rational singular homology isomorphism, the induced map of singular bars
is a rational homology isomorphism. -/
theorem quasiIso_singNerveMap_of_levels {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)
    (h : ∀ p, QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map (Φ.nerveMap.app (op ⦋p⦌)))
      ratCoeff)) :
    QuasiIso (SSet.chainComplexMap Φ.singNerveMap ratCoeff) :=
  quasiIso_diagSSetMap _ h

/-! ### Homotopy equivalences of levels -/

/-- A homotopy equivalence of spaces induces a homotopy equivalence of rational singular chains. -/
def singChainHomotopyEquiv {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : TopCat.Homotopy (f ≫ g) (𝟙 X)) (h₂ : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    HomotopyEquiv ((TopCat.toSSet.obj X).chainComplex ratCoeff)
      ((TopCat.toSSet.obj Y).chainComplex ratCoeff) where
  hom := SSet.chainComplexMap (TopCat.toSSet.map f) ratCoeff
  inv := SSet.chainComplexMap (TopCat.toSSet.map g) ratCoeff
  homotopyHomInvId := by
    have H := h₁.toSSet.chainComplexMap ratCoeff
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · rw [CategoryTheory.Functor.map_comp TopCat.toSSet]
      exact (((SSet.chainComplexFunctor _).obj ratCoeff).map_comp _ _).symm
    · rw [CategoryTheory.Functor.map_id TopCat.toSSet]
      exact ((SSet.chainComplexFunctor _).obj ratCoeff).map_id _
  homotopyInvHomId := by
    have H := h₂.toSSet.chainComplexMap ratCoeff
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · rw [CategoryTheory.Functor.map_comp TopCat.toSSet]
      exact (((SSet.chainComplexFunctor _).obj ratCoeff).map_comp _ _).symm
    · rw [CategoryTheory.Functor.map_id TopCat.toSSet]
      exact ((SSet.chainComplexFunctor _).obj ratCoeff).map_id _

theorem quasiIso_singChain_of_homotopyEquiv {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : TopCat.Homotopy (f ≫ g) (𝟙 X)) (h₂ : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map f) ratCoeff) :=
  (singChainHomotopyEquiv f g h₁ h₂).quasiIso_hom

/-- Level homotopy equivalences give a rational homology isomorphism of singular bars. -/
theorem quasiIso_singNerveMap_of_level_homotopyEquiv {A B : ContArrowCat.{0}}
    (Φ : ContArrowFunctor A B)
    (g : ∀ p : ℕ, B.internalNerve.obj (op ⦋p⦌) ⟶ A.internalNerve.obj (op ⦋p⦌))
    (h₁ : ∀ p, TopCat.Homotopy (Φ.nerveMap.app (op ⦋p⦌) ≫ g p) (𝟙 _))
    (h₂ : ∀ p, TopCat.Homotopy (g p ≫ Φ.nerveMap.app (op ⦋p⦌)) (𝟙 _)) :
    QuasiIso (SSet.chainComplexMap Φ.singNerveMap ratCoeff) :=
  quasiIso_singNerveMap_of_levels Φ fun p =>
    quasiIso_singChain_of_homotopyEquiv _ (g p) (h₁ p) (h₂ p)

end StableAdams.ConnectiveComplexKTheory
