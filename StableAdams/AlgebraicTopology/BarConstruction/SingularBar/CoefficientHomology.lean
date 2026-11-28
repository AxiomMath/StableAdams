module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Rows
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology of singular bars with arbitrary coefficients

For a ring `R` and a coefficient module `A : ModuleCat R` (in particular `ℤ`):

* `quasiIso_diagSSetMap_coeff` (columns) and `quasiIso_diagSSetMap_of_rows_coeff` (rows): a map of
  bisimplicial sets which is an `A`-homology isomorphism on every column / row is one on the
  diagonal (the generic `quasiIso_diag_of_columns`, `quasiIso_diag_of_rows`);
* `quasiIso_singNerveMap_of_level_homotopyEquiv_coeff`: level homotopy equivalences of a continuous
  internal functor give an `A`-homology isomorphism of the singular bars.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite StableAdams.SectionedFibrationClassification
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

variable {R : Type} [Ring R] (A : ModuleCat.{0} R)

/-- `A`-linearization of a bisimplicial set. -/
abbrev linBisimpC (X : BisimpSet) : BisimplicialObject (ModuleCat.{0} R) :=
  X ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj A)

/-- `A`-linearization of a map. -/
abbrev linBisimpMapC {X Y : BisimpSet} (f : X ⟶ Y) : linBisimpC A X ⟶ linBisimpC A Y :=
  Functor.whiskerRight f _

/-- The diagonal of the linearization is the linearization of the diagonal. -/
def diagLinIsoC (X : BisimpSet) :
    diag.obj (linBisimpC A X) ≅ diagSSet X ⋙ sigmaConst.obj A :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {Δ Δ'} θ => by
    erw [Category.comp_id, Category.id_comp]
    change (sigmaConst.obj A).map ((X.map θ).app Δ) ≫ (sigmaConst.obj A).map ((X.obj Δ').map θ) =
      (sigmaConst.obj A).map ((X.map θ).app Δ ≫ (X.obj Δ').map θ)
    rw [Functor.map_comp])

/-- The chain-level comparison. -/
def chainLinIsoC (X : BisimpSet) : F₂.obj (linBisimpC A X) ≅ (diagSSet X).chainComplex A :=
  (alternatingFaceMapComplex _).mapIso (diagLinIsoC A X)

/-- The arrow comparison. -/
def chainLinArrowIsoC {X Y : BisimpSet} (f : X ⟶ Y) :
    Arrow.mk (F₂.map (linBisimpMapC A f)) ≅ Arrow.mk (SSet.chainComplexMap (diagSSetMap f) A) :=
  Arrow.isoMk (chainLinIsoC A X) (chainLinIsoC A Y) (by
    ext n : 1
    simp only [Arrow.mk_hom, HomologicalComplex.comp_f, chainLinIsoC, Functor.mapIso_hom,
      alternatingFaceMapComplex_map_f, diagLinIsoC]
    erw [Category.comp_id, Category.id_comp]
    rfl)

/-- **Diagonal comparison by columns, coefficients `A`.** -/
theorem quasiIso_diagSSetMap_coeff {X Y : BisimpSet} (f : X ⟶ Y)
    (h : ∀ p, QuasiIso (SSet.chainComplexMap (f.app (op ⦋p⦌)) A)) :
    QuasiIso (SSet.chainComplexMap (diagSSetMap f) A) := by
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (chainLinArrowIsoC A f)).mp ?_
  exact quasiIso_diag_of_columns _ fun p => h p

/-- **Diagonal comparison by rows, coefficients `A`.** -/
theorem quasiIso_diagSSetMap_of_rows_coeff {X Y : BisimpSet} (f : X ⟶ Y)
    (h : ∀ q, QuasiIso (SSet.chainComplexMap (rowSSetMap f q) A)) :
    QuasiIso (SSet.chainComplexMap (diagSSetMap f) A) := by
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (chainLinArrowIsoC A f)).mp ?_
  exact quasiIso_diag_of_rows _ fun q => h q

/-- A homotopy equivalence of spaces gives a homotopy equivalence of `A`-chains. -/
def singChainHomotopyEquivC {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : TopCat.Homotopy (f ≫ g) (𝟙 X)) (h₂ : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    HomotopyEquiv ((TopCat.toSSet.obj X).chainComplex A) ((TopCat.toSSet.obj Y).chainComplex A) where
  hom := SSet.chainComplexMap (TopCat.toSSet.map f) A
  inv := SSet.chainComplexMap (TopCat.toSSet.map g) A
  homotopyHomInvId := by
    have H := h₁.toSSet.chainComplexMap A
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · rw [CategoryTheory.Functor.map_comp TopCat.toSSet]
      exact (((SSet.chainComplexFunctor _).obj A).map_comp _ _).symm
    · rw [CategoryTheory.Functor.map_id TopCat.toSSet]
      exact ((SSet.chainComplexFunctor _).obj A).map_id _
  homotopyInvHomId := by
    have H := h₂.toSSet.chainComplexMap A
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · rw [CategoryTheory.Functor.map_comp TopCat.toSSet]
      exact (((SSet.chainComplexFunctor _).obj A).map_comp _ _).symm
    · rw [CategoryTheory.Functor.map_id TopCat.toSSet]
      exact ((SSet.chainComplexFunctor _).obj A).map_id _

/-- **Level homotopy equivalences give an `A`-homology isomorphism of singular bars.** -/
theorem quasiIso_singNerveMap_of_level_homotopyEquiv_coeff {B C : ContArrowCat.{0}}
    (Φ : ContArrowFunctor B C)
    (g : ∀ p : ℕ, C.internalNerve.obj (op ⦋p⦌) ⟶ B.internalNerve.obj (op ⦋p⦌))
    (h₁ : ∀ p, TopCat.Homotopy (Φ.nerveMap.app (op ⦋p⦌) ≫ g p) (𝟙 _))
    (h₂ : ∀ p, TopCat.Homotopy (g p ≫ Φ.nerveMap.app (op ⦋p⦌)) (𝟙 _)) :
    QuasiIso (SSet.chainComplexMap Φ.singNerveMap A) :=
  quasiIso_diagSSetMap_coeff A _ fun p => (singChainHomotopyEquivC A _ (g p) (h₁ p) (h₂ p)).quasiIso_hom

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
