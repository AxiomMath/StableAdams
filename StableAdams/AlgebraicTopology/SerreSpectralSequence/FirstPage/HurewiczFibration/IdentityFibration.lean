module



public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularSet
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.LiftingFunction
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.IdentityFibration

/-!
# The skeletal filtration of `Sing B` as the Serre filtration of the identity fibration
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.EtaleHomotopyType.OddSphere.Fibration

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

section Identity

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {B : Type u} [TopologicalSpace B]

/-- The map `Sing (id)` induced by the identity of `B` is the identity of `Sing B`. -/
theorem singMap_id : singMap (ContinuousMap.id B) = 𝟙 (Sing B) := rfl

/-- The filtration `fil (𝟙 Y)` of `Y` over itself is the skeletal filtration. -/
theorem fil_id_eq_skeleton (Y : SSet.{u}) (d : ℕ) : fil (𝟙 Y) d = Y.skeleton d := rfl

/-- The Serre filtration of the identity fibration is the skeletal filtration of `Sing B`. -/
theorem fil_singMap_id (d : ℕ) :
    fil (singMap (ContinuousMap.id B)) d = (Sing B).skeleton d := rfl

end Identity

section H0

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C] [CategoryWithHomology C]
  (A : C)

/-- Naturality of the augmentation `H₀ → A` with respect to a map out of a simplicial set `X`
with `H₀ X ≅ A` (and a `0`-simplex `x` of `X`). -/
theorem homologyMap_comp_homology₀ε_of_isIso {X Y : SSet.{u}} (g : X ⟶ Y)
    [IsIso (X.homology₀ε A)] (x : X _⦋0⦌) :
    SSet.homologyMap g A 0 ≫ Y.homology₀ε A = X.homology₀ε A := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : A ⟶ X.homology A 0,
      Z = (X.chainComplex A).liftCycles (k := X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex A).homologyπ 0 := ⟨_, rfl⟩
  have hZ : Z ≫ X.homology₀ε A = 𝟙 A := by
    rw [hZdef, Category.assoc]
    exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε X A x
  have hZ' : Z = inv (X.homology₀ε A) := IsIso.eq_inv_of_inv_hom_id hZ
  have hepi : Epi Z := by
    rw [hZ']
    infer_instance
  have hZg : Z ≫ SSet.homologyMap g A 0 =
      (Y.chainComplex A).liftCycles (k := Y.ιChainComplex (g.app _ x)) 0 (by simp) (by simp) ≫
        (Y.chainComplex A).homologyπ 0 := by
    rw [hZdef, Category.assoc]
    erw [HomologicalComplex.homologyπ_naturality]
    rw [← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
    congr 2
    exact SSet.ι_chainComplexMap_f X Y g A x
  rw [← cancel_epi Z, ← Category.assoc, hZg, hZ]
  have := SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε Y A (g.app _ x)
  rw [← Category.assoc] at this
  exact this

end H0

section Row0

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {B : Type u} [TopologicalSpace B]

/-- The augmentation `H₀ → A` is an isomorphism for the singular simplicial set of a point. -/
instance isIso_homology₀ε_singFiberId (b : B) :
    IsIso (SSet.homology₀ε (Sing (fiber (ContinuousMap.id B) b)) A) :=
  inferInstanceAs (IsIso ((TopCat.of (fiber (ContinuousMap.id B) b)).singularHomology₀ε A))

end Row0

end StableAdams.EtaleHomotopyType.OddSphere.Serre
