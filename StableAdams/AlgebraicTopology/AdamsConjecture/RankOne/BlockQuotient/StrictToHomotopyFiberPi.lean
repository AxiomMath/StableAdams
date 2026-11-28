module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.MappingPathComparison
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.MappingPathFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedSmashFibration
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
universe u
namespace StableAdams.RankOneFiberDegree

private theorem map_along_section_track {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g) (x : X) {y : Y} (δ : Path (f x) y)
    (h : ∀ t, H (t,x) = δ t) :
    ∃ hg : g x = y, ∀ (n : ℕ) (v : HomotopyGroup (Fin n) X x),
      basepointChange δ n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg v := by
  have hg : g x = y := (H.apply_one x).symm.trans ((h 1).trans δ.target)
  subst y
  have hδ : homotopyTrack H x = δ := Path.ext (funext h)
  exact ⟨rfl, fun n v => hδ ▸ basepointChange_homotopy H x n v⟩

variable {A : RigSObj.{u}} (f : A ⟶ A) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) (i : Fin n)

local notation "Y" => (RF.obj A).X
local notation "Q" => realizedBlockProjection Y d J i
local notation "B₀" => SSet.toTop.obj (((Y).sec m J).obj (zeroRS m))
local notation "f₀" => realizedSectionMap (RF.map f) m J (zeroRS m)
local notation "U" => blockSubset d.toFun i.succ
local notation "s₀" => SSet.toTop.map (rQuotSec Y d J U)

/-- Transport along the actual section track compares the derived and strict
return on each homotopy group of the block fibre at its quotient mark. -/
theorem replacedBlockReturnedHomotopyFibre_sectionTrack_pi
    (b : B₀) (γ : Path (f₀ b) b)
    (L : C(fiberTop Q b × I, SSet.toTop.obj (rQuot Y d J U)))
    (hL : ∀ z, Q (L z) = γ z.2)
    (h₀ : ∀ z, L (z, 0) = (replacedBlockFibreMap f d J i b z).val)
    (hsec : ∀ t, L (SectionedGammaSpace.quotientPoint Y d J i.succ b, t) = s₀ (γ t)) :
    let x := SectionedGammaSpace.quotientPoint Y d J i.succ b
    let inc := strictHomotopyFibreMap Q b
    let derived := (replacedBlockReturnedHomotopyFibreMap f d J i b γ).hom.comp inc
    let strict := inc.comp (fibreLiftEndpoint Q γ L hL).hom
    let δ := replacedBlockReturnedHomotopyFibre_sectionTrack f d J i b γ
    ∃ hg : strict x = inc x, ∀ (k : ℕ) (v : HomotopyGroup (Fin k) _ x),
      basepointChange δ k (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map derived rfl v) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map strict hg v := by
  dsimp only
  exact map_along_section_track
    (replacedBlockLiftEndpoint_toReturnedHomotopyFibre_homotopy f d J i b γ L hL h₀) _
    (replacedBlockReturnedHomotopyFibre_sectionTrack f d J i b γ)
    (replacedBlockLiftEndpoint_toReturnedHomotopyFibre_sectionTrack f d J i b γ L hL h₀ hsec)

/-- The constant-path inclusion identifies strict and derived homotopy groups at the quotient mark. -/
noncomputable def replacedBlockStrictToDerivedPiEquiv (b : B₀) (k : ℕ) :
    let x := SectionedGammaSpace.quotientPoint Y d J i.succ b
    let inc := strictHomotopyFibreMap Q b
    HomotopyGroup (Fin k) _ x ≃ HomotopyGroup (Fin k) _ (inc x) := by
  intro x inc
  have hw : IsCubicalWeakEquivalence inc :=
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).2
      (StableAdams.ArithmeticFractureSquare.CanonicalFibreSource.actual_strict_to_mapping_path_weak Y d J U b
        (fun V _ => StableAdams.SectionedFibrationInvariance.RF_projection_kan A m J V))
  exact Equiv.ofBijective _ (hw.2.2 k x)

/-- The derived block return induces an operation on the strict fibre at
its section mark, using the section track at the moved basepoint. -/
noncomputable def replacedBlockDerivedReturnOnStrictPi (b : B₀) (γ : Path (f₀ b) b) (k : ℕ) :
    let x := SectionedGammaSpace.quotientPoint Y d J i.succ b
    HomotopyGroup (Fin k) _ x → HomotopyGroup (Fin k) _ x := by
  intro x v
  let inc := strictHomotopyFibreMap Q b
  let derived := (replacedBlockReturnedHomotopyFibreMap f d J i b γ).hom.comp inc
  let δ := replacedBlockReturnedHomotopyFibre_sectionTrack f d J i b γ
  exact (replacedBlockStrictToDerivedPiEquiv d J i b k).symm
    (basepointChange δ k (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map derived rfl v))

/-- A section-preserving lift realizes the derived action on the strict
homotopy groups at the mark, simultaneously in all degrees. -/
theorem replacedBlockDerivedReturnOnStrictPi_eq_lift
    (b : B₀) (γ : Path (f₀ b) b)
    (L : C(fiberTop Q b × I, SSet.toTop.obj (rQuot Y d J U)))
    (hL : ∀ z, Q (L z) = γ z.2)
    (h₀ : ∀ z, L (z, 0) = (replacedBlockFibreMap f d J i b z).val)
    (hs : ∀ t, L (SectionedGammaSpace.quotientPoint Y d J i.succ b, t) = s₀ (γ t)) :
    let x := SectionedGammaSpace.quotientPoint Y d J i.succ b
    let g := (fibreLiftEndpoint Q γ L hL).hom
    ∃ hg : g x = x, ∀ (k : ℕ) (v : HomotopyGroup (Fin k) _ x),
      replacedBlockDerivedReturnOnStrictPi f d J i b γ k v =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg v := by
  intro x g
  have hg : g x = x := Subtype.ext ((hs 1).trans (congrArg s₀ γ.target))
  refine ⟨hg, fun k v => ?_⟩
  obtain ⟨_, h⟩ := replacedBlockReturnedHomotopyFibre_sectionTrack_pi f d J i b γ L hL h₀ hs
  apply (replacedBlockStrictToDerivedPiEquiv d J i b k).injective
  rw [replacedBlockDerivedReturnOnStrictPi, Equiv.apply_symm_apply]
  exact (h k v).trans (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply
    (strictHomotopyFibreMap Q b) rfl g hg v).symm

end StableAdams.RankOneFiberDegree
