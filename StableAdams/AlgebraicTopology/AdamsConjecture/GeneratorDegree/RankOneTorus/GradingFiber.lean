module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseLevelwise
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.ZeroSpaceMap
import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank one in the zero space of the replaced arithmetic fracture square

The rank-one grading fibre of the base of the actual replaced topological fracture square maps into
level zero before and after spectrification replacement. Both inclusions strictly intertwine the
Adams endomorphism. This is the base before the functorial classifying replacement.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SegalSphereSpectrum

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "R" => Constr.RF.obj (AFS.afsObj (kapAn p E eP eS eE e₁ e₃))
local notation "ψ" => Constr.RF.map (psiAFSTop p E eP eS eE e₁ e₃)

/-- The graded zero-section base of the replaced fracture square. -/
abbrev base : GradedGamma.{1} := (R).X.zeroGraded

/-- The induced Adams endomorphism on that graded base. -/
abbrev adams : GradedHom (base p E eP eS eE e₁ e₃) (base p E eP eS eE e₁ e₃) :=
  RigSHom.zeroNatGraded (show RigSHom (R).X (R).X from ψ)

local notation "G" => base p E eP eS eE e₁ e₃
local notation "f" => adams p E eP eS eE e₁ e₃

/-- The grading vector that is one at the sole non-basepoint. -/
def rankOne : Vec 1 := ⟨fun j => if j = 0 then 0 else 1, by simp⟩

/-- The rank-one grading fibre of the replaced fracture base evaluated at `𝟏`. -/
abbrev X₁ : SSet.{1} := (G).fiber 1 rankOne

/-- The restriction of the actual Adams map to the rank-one grading fibre. -/
abbrev f₁ : X₁ p E eP eS eE e₁ e₃ ⟶ X₁ p E eP eS eE e₁ e₃ := (f).fiberMap 1 rankOne

local notation "X" => X₁ p E eP eS eE e₁ e₃
local notation "fX" => f₁ p E eP eS eE e₁ e₃

/-- The rank-one inclusion into the level-zero space of the Segal spectrum of the same base. -/
def incl : X ⟶ PtSSet.toSSet.obj ((G).E.nabla.E 0) :=
  fv G 1 rankOne ≫ PtSSet.toSSet.map (G).E.nablaZeroIso.inv

/-- The actual rank-one inclusion intertwines the Adams maps before spectrum replacement. -/
theorem incl_adams :
    fX ≫ incl p E eP eS eE e₁ e₃ =
      incl p E eP eS eE e₁ e₃ ≫ PtSSet.toSSet.map ((GammaSpace.nablaMap (f).f).f 0) := by
  let U := PtSSet.toSSet
  let i := (G).E.nablaZeroIso.inv
  let a := (f).f.hom.app (FinPt.of 1)
  let b := GammaSpace.nablaLevelMap (f).f 0
  have h : U.map a ≫ U.map i = U.map i ≫ U.map b :=
    (U.map_comp a i).symm.trans
      ((congrArg U.map (ParametrizedSpectrification.nablaZeroIso_inv_naturality (f).f).symm).trans (U.map_comp i b))
  exact paste_sq (fiberMap_fv f 1 rankOne).symm h

/-- The rank-one inclusion into the level-zero space of the specified `qSpectrum`. -/
def inclQ : X ⟶ PtSSet.toSSet.obj ((G).E.nabla.qSpectrum.E 0) :=
  fv G 1 rankOne ≫ PtSSet.toSSet.map (zeroMapQ (G).E)

/-- The comparison uses the actual unit of `qSpectrum`. -/
theorem inclQ_unit :
    inclQ p E eP eS eE e₁ e₃ =
      incl p E eP eS eE e₁ e₃ ≫ PtSSet.toSSet.map ((Spectrum.qUnitNat.app (G).E.nabla).f 0) := by
  let U := PtSSet.toSSet
  let i := (G).E.nablaZeroIso.inv
  let u := (Spectrum.qUnitNat.app (nablaFunctor.obj (G).E)).f 0
  exact (congrArg (fv G 1 rankOne ≫ ·) (U.map_comp i u)).trans (Category.assoc _ _ _).symm

/-- The rank-one inclusion still intertwines the Adams maps after spectrum replacement. -/
theorem inclQ_adams :
    fX ≫ inclQ p E eP eS eE e₁ e₃ = inclQ p E eP eS eE e₁ e₃ ≫
      PtSSet.toSSet.map ((Spectrum.qFunctor.map (GammaSpace.nablaMap (f).f)).f 0) := by
  let U := PtSSet.toSSet
  let i := zeroMapQ (G).E
  let a := (f).f.hom.app (FinPt.of 1)
  let b := (Spectrum.qFunctor.map (nablaFunctor.map (f).f)).f 0
  have h : U.map a ≫ U.map i = U.map i ≫ U.map b :=
    (U.map_comp a i).symm.trans ((congrArg U.map (zeroMapQ_natural (f).f)).trans (U.map_comp i b))
  exact paste_sq (fiberMap_fv f 1 rankOne).symm h

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
