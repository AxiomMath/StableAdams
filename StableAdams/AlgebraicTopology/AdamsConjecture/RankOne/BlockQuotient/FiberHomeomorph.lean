module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.FiberLiftScalar
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.CollapseQuotientIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-! Compare the actual unary fibre with its literal block quotient. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.RankOneFiberDegree

theorem blockSubset_id_eq_sing {n : ℕ} (i : Fin n) :
    blockSubset (𝟙 (FinPt.of n) : FinPt.Hom (FinPt.of n) (FinPt.of n)).toFun i.succ = sing i := by
  apply RigidSubset.ext
  ext a
  change a ∈ pointedFibre (𝟙 (FinPt.of n) : FinPt.Hom (FinPt.of n) (FinPt.of n)).toFun 0 i.succ ↔
    a ∈ ({0, i.succ} : Finset (Fin (n + 1)))
  simp only [mem_pointedFibre, FinPt.id_toFun, id_eq, Finset.mem_insert, Finset.mem_singleton]

section Quotient

variable {G : GradedGamma.{u}} (A : RigS G) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) (j : Fin m) (U : RS m) (hU : U = sing j)

/-- The quotient arrow, using the equality identifying the given support
with the unary support. -/
def realizedUnaryQuotientMap :
    SSet.toTop.obj ((A.sec m J).obj (sing j)) ⟶ SSet.toTop.obj (rQuot A d J U) :=
  SSet.toTop.map (eqToHom (congrArg (A.sec m J).obj hU.symm) ≫ rQuotMap A d J U)

theorem realizedUnaryQuotientMap_projection :
    realizedUnaryQuotientMap A d J j U hU ≫ SSet.toTop.map (rQuotProj A d J U) =
      SSet.toTop.map (rretr A J (sing j)) := by
  subst U
  simp only [realizedUnaryQuotientMap, eqToHom_refl, Category.id_comp]
  rw [← SSet.toTop.map_comp, rQuotMap_proj]

theorem realizedUnaryQuotientMap_section :
    SSet.toTop.map (rzsec A J (sing j)) ≫ realizedUnaryQuotientMap A d J j U hU =
      SSet.toTop.map (rQuotSec A d J U) := by
  subst U
  simp only [realizedUnaryQuotientMap, eqToHom_refl, Category.id_comp]
  rw [← SSet.toTop.map_comp, rzsec_quotMap]

theorem isIso_realizedUnaryQuotientMap :
    IsIso (realizedUnaryQuotientMap A d J j U hU) := by
  subst U
  simp only [realizedUnaryQuotientMap, eqToHom_refl, Category.id_comp]
  let := isIso_rQuotMap_sing A d J j
  infer_instance

theorem realizedUnaryQuotientMap_natural (f : RigSHom A A) :
    SSet.toTop.map (f.φ m J (sing j)) ≫ realizedUnaryQuotientMap A d J j U hU =
      realizedUnaryQuotientMap A d J j U hU ≫ SSet.toTop.map (rQuotMapH f d J U) := by
  subst U
  simp only [realizedUnaryQuotientMap, eqToHom_refl, Category.id_comp]
  rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, quotMap_rQuotMapH]

end Quotient

variable (A : RigSObj.{u}) {n : ℕ} (J : Vec n) (i : Fin n)

local notation "Y" => (RF.obj A).X
local notation "D" => (𝟙 (FinPt.of n) : FinPt.Hom (FinPt.of n) (FinPt.of n))
local notation "U" => blockSubset (D).toFun i.succ
local notation "v" => realizedUnaryQuotientMap Y D J i U (blockSubset_id_eq_sing i)
local notation "P" => realizedProjection (RF.obj A) n J (sing i)
local notation "Q" => realizedBlockProjection Y D J i
local notation "Z" => SSet.toTop.obj (((Y).sec n J).obj (zeroRS n))

/-- The total-space homeomorphism of the literal unary quotient arrow. -/
def realizedUnaryBlockQuotientHomeo :
    SSet.toTop.obj (((Y).sec n J).obj (sing i)) ≃ₜ SSet.toTop.obj (rQuot Y D J U) := by
  let := isIso_realizedUnaryQuotientMap Y D J i U (blockSubset_id_eq_sing i)
  exact TopCat.homeoOfIso (asIso v)

/-- At the same anchor the exact quotient arrow restricts to a homeomorphism
of the original unary fibre with its literal quotient fibre. -/
def replacedUnaryBlockFibreHomeo (b : Z) : fiberTop P b ≃ₜ fiberTop Q b :=
  (realizedUnaryBlockQuotientHomeo A J i).subtype fun x => by
    change P x = b ↔ Q (realizedUnaryBlockQuotientHomeo A J i x) = b
    have h : Q (realizedUnaryBlockQuotientHomeo A J i x) = P x :=
      ConcreteCategory.congr_hom
        (realizedUnaryQuotientMap_projection Y D J i U (blockSubset_id_eq_sing i)) x
    exact ⟨h.trans, h.symm.trans⟩

@[simp] theorem replacedUnaryBlockFibreHomeo_apply_val (b : Z) (x : fiberTop P b) :
    (replacedUnaryBlockFibreHomeo A J i b x).val = v x.val := rfl

theorem replacedUnaryBlockFibreHomeo_section (b : Z) :
    replacedUnaryBlockFibreHomeo A J i b (secF ((Y).sec n J ⋙ SSet.toTop) (sing i) b) =
      quotientPoint Y D J i.succ b := by
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (realizedUnaryQuotientMap_section Y D J i U (blockSubset_id_eq_sing i)) b

theorem replacedUnaryBlockFibreHomeo_natural (f : A ⟶ A) (b : Z) (x : fiberTop P b) :
    replacedUnaryBlockFibreHomeo A J i (realizedSectionMap (RF.map f) n J (zeroRS n) b)
        (replacedFibreMap f n J (sing i) b x) =
      replacedBlockFibreMap f D J i b (replacedUnaryBlockFibreHomeo A J i b x) := by
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (realizedUnaryQuotientMap_natural Y D J i U (blockSubset_id_eq_sing i) (RF.map f)) x.val

end StableAdams.RankOneFiberDegree
