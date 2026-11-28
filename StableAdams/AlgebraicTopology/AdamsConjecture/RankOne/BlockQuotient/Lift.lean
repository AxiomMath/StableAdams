module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.FiberHomeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-! Transport a specified unary lift through the exact block quotient arrow. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.RankOneFiberDegree

variable {A : RigSObj.{u}} {n : ℕ} (J : Vec n) (i : Fin n)

local notation "Y" => (RF.obj A).X
local notation "D" => (𝟙 (FinPt.of n) : FinPt.Hom (FinPt.of n) (FinPt.of n))
local notation "U" => blockSubset (D).toFun i.succ
local notation "P" => realizedProjection (RF.obj A) n J (sing i)
local notation "Q" => realizedBlockProjection Y D J i
local notation "Z" => SSet.toTop.obj (((Y).sec n J).obj (zeroRS n))
local notation "E" => SSet.toTop.obj (((Y).sec n J).obj (sing i))
local notation "T" => SSet.toTop.obj (rQuot Y D J U)
local notation "v" => realizedUnaryBlockQuotientHomeo A J i
local notation "e" => replacedUnaryBlockFibreHomeo A J i

/-- Transport the actual strict unary lift pointwise through the quotient. -/
def replacedUnaryBlockLift (a : Z) (L : C(fiberTop P a × I, E)) : C(fiberTop Q a × I, T) :=
  (v : C(E, T)).comp (L.comp (((e a).symm : C(fiberTop Q a, fiberTop P a)).prodMap (ContinuousMap.id I)))

theorem replacedUnaryBlockLift_over (a : Z) {x b : Z} (γ : Path x b)
    (L : C(fiberTop P a × I, E)) (hL : ∀ z, P (L z) = γ z.2)
    (z : fiberTop Q a × I) :
    Q (replacedUnaryBlockLift J i a L z) = γ z.2 := by
  let y := L ((e a).symm z.1, z.2)
  exact (ConcreteCategory.congr_hom
    (realizedUnaryQuotientMap_projection Y D J i U (blockSubset_id_eq_sing i)) y).trans
    (hL ((e a).symm z.1, z.2))

theorem replacedUnaryBlockLift_zero (f : A ⟶ A) (a : Z) (L : C(fiberTop P a × I, E))
    (h₀ : ∀ z, L (z, 0) = (replacedFibreMap f n J (sing i) a z).val)
    (z : fiberTop Q a) :
    replacedUnaryBlockLift J i a L (z, 0) = (replacedBlockFibreMap f D J i a z).val := by
  let x := (e a).symm z
  change v (L (x, 0)) = _
  rw [h₀]
  have h := congrArg Subtype.val (replacedUnaryBlockFibreHomeo_natural A J i f a x)
  exact h.trans (congrArg (fun w => (replacedBlockFibreMap f D J i a w).val)
    ((e a).apply_symm_apply z))

theorem replacedUnaryBlockLift_section (a : Z) {x b : Z} (γ : Path x b)
    (L : C(fiberTop P a × I, E))
    (hs : ∀ t, L (secF ((Y).sec n J ⋙ SSet.toTop) (sing i) a, t) =
      SSet.toTop.map (rzsec Y J (sing i)) (γ t)) (t : I) :
    replacedUnaryBlockLift J i a L (quotientPoint Y D J i.succ a, t) =
      SSet.toTop.map (rQuotSec Y D J U) (γ t) := by
  change v (L ((e a).symm (quotientPoint Y D J i.succ a), t)) = _
  rw [← replacedUnaryBlockFibreHomeo_section A J i a, Homeomorph.symm_apply_apply, hs]
  exact ConcreteCategory.congr_hom
    (realizedUnaryQuotientMap_section Y D J i U (blockSubset_id_eq_sing i)) (γ t)

/-- The endpoints of the two lifts are strictly conjugate at the actual
starting and ending anchors via the same quotient arrow. -/
theorem replacedUnaryBlockLift_endpoint (a : Z) {x b : Z} (γ : Path x b)
    (L : C(fiberTop P a × I, E)) (hL : ∀ z, P (L z) = γ z.2)
    (z : fiberTop P a) :
    fibreLiftEndpoint Q γ (replacedUnaryBlockLift J i a L)
      (replacedUnaryBlockLift_over J i a γ L hL) (e a z) =
      e b (fibreLiftEndpoint P γ L hL z) := by
  apply Subtype.ext
  change v (L ((e a).symm (e a z), 1)) = v (L (z, 1))
  rw [Homeomorph.symm_apply_apply]

end StableAdams.RankOneFiberDegree
