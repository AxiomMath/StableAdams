module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.GeneratorRelativeCW
import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.HomotopyComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.ArithmeticFractureSquare.Telescope

noncomputable section
namespace StableAdams.RankOneFiberDegree

variable {A : Type 1} {B : Type} [TopologicalSpace A] [TopologicalSpace B]
variable {a : A} {b : B} (E : BasedHomotopyEquiv A B a b)

def descendedFrameMap (l : C(A, A)) : C(B, B) :=
  E.toFun.comp (l.comp E.invFun)

theorem descendedFrameMap_base (l : C(A, A)) (hl : l a = a) :
    descendedFrameMap E l b = b := by
  change E.toFun (l (E.invFun b)) = b
  rw [E.inv_map_base, hl, E.map_base]

private def frameLiftForward : C(A, ULift.{1} B) := (upC B).comp E.toFun
private def frameLiftBackward : C(ULift.{1} B, A) := E.invFun.comp (downC B)

private def frameLiftLeft :
    ((frameLiftBackward E).comp (frameLiftForward E)).Homotopy (.id A) :=
  E.left.toHomotopy.cast (by ext; rfl) rfl

private def frameLiftRight :
    ((frameLiftForward E).comp (frameLiftBackward E)).Homotopy (.id (ULift.{1} B)) :=
  ((ContinuousMap.Homotopy.refl (upC B)).comp
    (E.right.toHomotopy.compContinuousMap (downC B))).cast (by ext; rfl) (by ext; rfl)

theorem descendedFrameMap_homology_scalar (l : C(A, A)) (R : Type 1) [CommRing R]
    (k : ℕ) (s : ℤ)
    (hs : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom l)) (ModuleCat.of R R) k =
      s • 𝟙 _) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (uliftC.{1} (descendedFrameMap E l))))
      (ModuleCat.of R R) k = s • 𝟙 _ := by
  let F := TopCat.ofHom (frameLiftForward E)
  let G := TopCat.ofHom (frameLiftBackward E)
  let HF := SSet.homologyMap (TopCat.toSSet.map F) (ModuleCat.of R R) k
  let HG := SSet.homologyMap (TopCat.toSSet.map G) (ModuleCat.of R R) k
  have hfg : HF ≫ HG = 𝟙 _ := by
    have h : (F ≫ G).hom.Homotopy (TopCat.ofHom (.id A)).hom := frameLiftLeft E
    have hh := SSet.Homotopy.congr_homologyMap (TopCat.Homotopy.toSSet h)
      (ModuleCat.of R R) k
    change _ = SSet.homologyMap (TopCat.toSSet.map (𝟙 _)) (ModuleCat.of R R) k at hh
    rw [CategoryTheory.Functor.map_comp, SSet.homologyMap_comp,
      CategoryTheory.Functor.map_id, SSet.homologyMap_id] at hh
    exact hh
  have hgf : HG ≫ HF = 𝟙 _ := by
    have h : (G ≫ F).hom.Homotopy (TopCat.ofHom (.id (ULift.{1} B))).hom := frameLiftRight E
    have hh := SSet.Homotopy.congr_homologyMap (TopCat.Homotopy.toSSet h)
      (ModuleCat.of R R) k
    change _ = SSet.homologyMap (TopCat.toSSet.map (𝟙 _)) (ModuleCat.of R R) k at hh
    rw [CategoryTheory.Functor.map_comp, SSet.homologyMap_comp,
      CategoryTheory.Functor.map_id, SSet.homologyMap_id] at hh
    exact hh
  have hi : IsIso HF := ⟨⟨HG, hfg, hgf⟩⟩
  have sq : (TopCat.ofHom l ≫ F).hom.Homotopy
      (F ≫ TopCat.ofHom (uliftC.{1} (descendedFrameMap E l))).hom :=
    ((ContinuousMap.Homotopy.refl ((frameLiftForward E).comp l)).comp
      (frameLiftLeft E).symm).cast (by ext; rfl) (by ext; rfl)
  exact homologyMap_scalar_of_homotopy_comparison R k s
    (TopCat.ofHom l) (TopCat.ofHom (uliftC.{1} (descendedFrameMap E l))) F hi sq hs

end StableAdams.RankOneFiberDegree
