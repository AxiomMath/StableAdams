module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.RelativeHomology
import all TauCeti.AlgebraicTopology.Singular.Contractible
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.PathSpace.Moore
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Set AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open TauCeti

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.BinarySmashRelativeHomology

variable {A B A' B' : PSpace.{u}} (f : C(A.X, A'.X)) (g : C(B.X, B'.X))
  (hf : f A.pt = A'.pt) (hg : g B.pt = B'.pt)
  (hA : IsClosedHEP.{u} ({A.pt} : Set A.X)) (hB : IsClosedHEP.{u} ({B.pt} : Set B.X))
  (hA' : IsClosedHEP.{u} ({A'.pt} : Set A'.X)) (hB' : IsClosedHEP.{u} ({B'.pt} : Set B'.X))
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete PUnit.{u+1}) C] (R : C)

include hA hB hA' hB' in
theorem isIso_homologyMap_smash_of_relative (k : ℕ)
    (hrel : IsIso (TopPair.singularHomologyMap (productPairMap f g hf hg) R (k + 1))) :
    IsIso (((singularHomologyFunctor C (k + 1)).obj R).map
      (TopCat.ofHom (smashMap f g hf hg))) := by
  have hc := congrArg ((TopPair.singularHomologyFunctor R (k + 1)).map)
    (collapsePairMap_naturality f g hf hg)
  rw [Functor.map_comp, Functor.map_comp] at hc
  change TopPair.singularHomologyMap (productPairMap f g hf hg) R (k + 1) ≫
    TopPair.singularHomologyMap (collapsePairMap A' B') R (k + 1) =
    TopPair.singularHomologyMap (collapsePairMap A B) R (k + 1) ≫
    TopPair.singularHomologyMap (smashPairMap f g hf hg) R (k + 1) at hc
  have := isIso_collapsePairMap A B hA hB R (k + 1)
  have := isIso_collapsePairMap A' B' hA' hB' R (k + 1)
  have hs : IsIso (TopPair.singularHomologyMap (smashPairMap f g hf hg) R (k + 1)) := by
    rw [← isIso_comp_left_iff
      (TopPair.singularHomologyMap (collapsePairMap A B) R (k + 1)), ← hc]
    infer_instance
  have hn := singularHomologyIsoOfSubsetSingleton_hom_naturality R k
    (smashMap f g hf hg) (smashMap_base f g hf hg)
  rw [← isIso_comp_right_iff
    (((singularHomologyFunctor C (k + 1)).obj R).map (TopCat.ofHom (smashMap f g hf hg)))
    (singularHomologyIsoOfSubsetSingleton R k (smashBase A'.pt B'.pt)).hom, hn]
  exact IsIso.comp_isIso' (by infer_instance) hs

include hA hB hA' hB' in
theorem isIso_homologyMap_smash (k : ℕ)
    (hp : ∀ j ∈ ({k, k + 1} : Set ℕ), IsIso
      (((singularHomologyFunctor C j).obj R).map
        (TopCat.ofHom (BinaryCoordinateWedge.productMap f g))))
    (hw : ∀ j ∈ ({k, k + 1} : Set ℕ), IsIso
      (((singularHomologyFunctor C j).obj R).map
        (TopCat.ofHom (BinaryCoordinateWedge.map f g hf hg)))) :
    IsIso (((singularHomologyFunctor C (k + 1)).obj R).map
      (TopCat.ofHom (smashMap f g hf hg))) := by
  apply isIso_homologyMap_smash_of_relative f g hf hg hA hB hA' hB' R k
  apply TopPair.isIso_singularHomologyMap_of_isIso R (productPairMap f g hf hg) (k + 1)
  · exact hp (k + 1) (by simp)
  · exact hw (k + 1) (by simp)
  · intro m hm
    have hm' : m = k := Nat.add_right_cancel hm
    subst m
    exact hp k (by simp)
  · intro m hm
    have hm' : m = k := Nat.add_right_cancel hm
    subst m
    exact hw k (by simp)

variable [UCompactlyGeneratedSpace.{u} A.X] [UCompactlyGeneratedSpace.{u} B.X]
  [UCompactlyGeneratedSpace.{u} A'.X] [UCompactlyGeneratedSpace.{u} B'.X]
  [T2Space A.X] [T2Space B.X] [T2Space A'.X] [T2Space B'.X]
  [HasExactColimitsOfShape (Discrete BinaryCoordinateWedge.Index.{u}) C]

end StableAdams.ArithmeticFractureSquare.BinarySmashRelativeHomology
