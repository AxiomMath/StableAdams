module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.Product
public import StableAdams.AlgebraicTopology.SingularHomology.Smash.RelativeHomology
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.StablyFree.Basic
import StableAdams.AlgebraicTopology.SingularHomology.Smash.RelativeComparison
import StableAdams.AlgebraicTopology.SingularHomology.Smash.SimplyConnected
import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Kification
import TauCeti.Algebra.Category.ModuleCat.AB
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Topology AlgebraicTopology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.NDR
open TauCeti

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.SmashHomologyCompleteComparison

theorem isIso_homologyMap_zero {C : Type v} [Category.{w} C] [Abelian C]
    [HasCoproducts.{u} C] (R : C) {X Y : TopCat.{u}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) :
    IsIso (((singularHomologyFunctor C 0).obj R).map f) := by
  rw [← isIso_comp_right_iff
    (((singularHomologyFunctor C 0).obj R).map f) (Y.singularHomology₀ε R),
    singularHomologyMap_singularHomology₀ε]
  infer_instance

section Product

variable {K : Type u} [CommRing K] {A B A' B' : PSpace.{u}}
  (f : C(A.X, A'.X)) (g : C(B.X, B'.X))

theorem isIso_homologyMap_kProduct
    [∀ n, Projective (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A.X) n)]
    [∀ n, Projective (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B.X) n)]
    [∀ n, Projective (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A'.X) n)]
    [∀ n, Projective (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B'.X) n)]
    [∀ n, IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom f) n)]
    [∀ n, IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom g) n)]
    (n : ℕ) : IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K))
      (TopCat.ofHom (BinaryCoordinateWedge.productMap f g)) n) := by
  have h : CubeAttachment.IsHomologyEquiv (𝟙_ (ModuleCat.{u} K))
      (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) :=
    fun j ↦ SmashHomologyInputs.isIso_homologyMap_prod (TopCat.ofHom f) (TopCat.ofHom g) j
  exact CubeAttachment.IsHomologyEquiv.kMap _ h n

end Product

section Smash

variable {A B A' B' : PSpace.{u}}
  [UCompactlyGeneratedSpace.{u} A.X] [UCompactlyGeneratedSpace.{u} B.X]
  [UCompactlyGeneratedSpace.{u} A'.X] [UCompactlyGeneratedSpace.{u} B'.X]
  [T2Space A.X] [T2Space B.X] [T2Space A'.X] [T2Space B'.X]
  [SimplyConnectedSpace A.X] [SimplyConnectedSpace B.X]
  [SimplyConnectedSpace A'.X] [SimplyConnectedSpace B'.X]
  (f : C(A.X, A'.X)) (g : C(B.X, B'.X))
  (hf : f A.pt = A'.pt) (hg : g B.pt = B'.pt)
  (hA : IsClosedHEP.{u} ({A.pt} : Set A.X)) (hB : IsClosedHEP.{u} ({B.pt} : Set B.X))
  (hA' : IsClosedHEP.{u} ({A'.pt} : Set A'.X)) (hB' : IsClosedHEP.{u} ({B'.pt} : Set B'.X))
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete PUnit.{u+1}) C]
  [HasExactColimitsOfShape (Discrete BinaryCoordinateWedge.Index.{u}) C] (R : C)

include hA hB hA' hB' in
theorem isIso_homologyMap_smash (n : ℕ)
    (hp : ∀ j, IsIso (((singularHomologyFunctor C j).obj R).map
      (TopCat.ofHom (BinaryCoordinateWedge.productMap f g))))
    (hfac : ∀ j i, IsIso (((singularHomologyFunctor C j).obj R).map
      (TopCat.ofHom (BinaryCoordinateWedge.familyMap f g i)))) :
    IsIso (((singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (BinarySmashRelativeHomology.smashMap f g hf hg))) := by
  cases n with
  | zero =>
    have := BinarySmashSimplyConnected.smash_simplyConnected A B hA hB
    have := BinarySmashSimplyConnected.smash_simplyConnected A' B' hA' hB'
    exact isIso_homologyMap_zero R _
  | succ n =>
    apply BinarySmashRelativeHomology.isIso_homologyMap_smash
      f g hf hg hA hB hA' hB' R n (fun j _ ↦ hp j)
    intro j _
    cases j with
    | zero =>
      have := BinarySmashSimplyConnected.wedge_pathConnected A B
      have := BinarySmashSimplyConnected.wedge_pathConnected A' B'
      exact isIso_homologyMap_zero R _
    | succ j =>
      exact BinaryCoordinateWedge.isIso_homologyMap_map f g hf hg hA hB hA' hB' R j
        (hfac (j + 1))

end Smash

section FreeSmash

variable {K : Type u} [CommRing K] {A B A' B' : PSpace.{u}}
  [UCompactlyGeneratedSpace.{u} A.X] [UCompactlyGeneratedSpace.{u} B.X]
  [UCompactlyGeneratedSpace.{u} A'.X] [UCompactlyGeneratedSpace.{u} B'.X]
  [T2Space A.X] [T2Space B.X] [T2Space A'.X] [T2Space B'.X]
  [SimplyConnectedSpace A.X] [SimplyConnectedSpace B.X]
  [SimplyConnectedSpace A'.X] [SimplyConnectedSpace B'.X]
  (f : C(A.X, A'.X)) (g : C(B.X, B'.X))
  (hf : f A.pt = A'.pt) (hg : g B.pt = B'.pt)
  (hA : IsClosedHEP.{u} ({A.pt} : Set A.X)) (hB : IsClosedHEP.{u} ({B.pt} : Set B.X))
  (hA' : IsClosedHEP.{u} ({A'.pt} : Set A'.X)) (hB' : IsClosedHEP.{u} ({B'.pt} : Set B'.X))

include hA hB hA' hB' in
theorem isIso_homologyMap_smash_of_projective
    [∀ n, Projective (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A.X) n)]
    [∀ n, Projective (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B.X) n)]
    [∀ n, Projective (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A'.X) n)]
    [∀ n, Projective (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B'.X) n)]
    [∀ n, IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom f) n)]
    [∀ n, IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom g) n)]
    (n : ℕ) : IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K))
      (TopCat.ofHom (BinarySmashRelativeHomology.smashMap f g hf hg)) n) := by
  apply isIso_homologyMap_smash f g hf hg hA hB hA' hB' (𝟙_ (ModuleCat.{u} K)) n
    (isIso_homologyMap_kProduct f g)
  intro j i
  rcases i with ⟨i⟩
  cases i
  · change IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom g) j)
    infer_instance
  · change IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom f) j)
    infer_instance

include hA hB hA' hB' in
theorem isIso_homologyMap_smash_of_free
    [∀ n, Module.Free K (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A.X) n)]
    [∀ n, Module.Free K (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B.X) n)]
    [∀ n, IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom f) n)]
    [∀ n, IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom g) n)]
    (n : ℕ) : IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K))
      (TopCat.ofHom (BinarySmashRelativeHomology.smashMap f g hf hg)) n) := by
  have : ∀ j, Module.Free K
      (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A'.X) j) :=
    fun j ↦ SmashHomologyInputs.free_of_homology_iso _ (TopCat.ofHom f) j
  have : ∀ j, Module.Free K
      (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B'.X) j) :=
    fun j ↦ SmashHomologyInputs.free_of_homology_iso _ (TopCat.ofHom g) j
  exact isIso_homologyMap_smash_of_projective f g hf hg hA hB hA' hB' n

end FreeSmash

end StableAdams.ArithmeticFractureSquare.SmashHomologyCompleteComparison
