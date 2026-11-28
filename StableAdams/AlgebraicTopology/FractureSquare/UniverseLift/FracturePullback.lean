module

public import StableAdams.AlgebraicTopology.FractureSquare.UniverseLift.Completion
public import StableAdams.AlgebraicTopology.FractureSquare.UniverseLift.HomotopyPullbackHomeomorph
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
public import StableAdams.AlgebraicTopology.Completion.UniverseLift.ModPCompletion

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal
open scoped Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ModP

private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev Q₀ := ratCompletionFunctor.{0}
private abbrev Q₁ := ratCompletionFunctor.{1}
private abbrev C₀ (p : ℕ) [Fact p.Prime] := completionFunctor.{0} p
private abbrev C₁ (p : ℕ) [Fact p.Prime] := completionFunctor.{1} p

private theorem realSmallLift_natural {X Y : SSet.{0}} (f : X ⟶ Y) :
    (SSet.toTop.map (U.map f)).hom.comp ((realULiftHomeo.{1, 0} X).symm : C(_, _)) =
      ((realULiftHomeo.{1, 0} Y).symm : C(_, _)).comp (SSet.toTop.map f).hom := by
  ext x
  let z := (realULiftHomeo.{1, 0} X).symm x
  have h := congrArg (fun φ => (ConcreteCategory.hom φ) z)
    (realULiftIso_naturality.{1, 0} f)
  simp only [ConcreteCategory.comp_apply] at h
  apply (realULiftHomeo.{1, 0} Y).injective
  change (realULiftHomeo.{1, 0} Y) ((SSet.toTop.map (U.map f)).hom z) =
    (realULiftHomeo.{1, 0} Y) ((realULiftHomeo.{1, 0} Y).symm ((SSet.toTop.map f).hom x))
  rw [Homeomorph.apply_symm_apply]
  change ((realULiftIso.{1, 0} Y).hom ((SSet.toTop.map (U.map f)).hom z)).down =
    (SSet.toTop.map f).hom x
  rw [h]
  exact congrArg (SSet.toTop.map f).hom ((realULiftHomeo.{1, 0} X).apply_symm_apply x)

private def realLiftAlong {X : SSet.{0}} {Y : SSet.{1}} (i : U.obj X ≅ Y) :
    SSet.toTop.{0}.obj X ≃ₜ SSet.toTop.{1}.obj Y :=
  (realULiftHomeo.{1, 0} X).symm.trans (TopCat.homeoOfIso (SSet.toTop.mapIso i))

private theorem realLiftAlong_square {X Y : SSet.{0}} {X' Y' : SSet.{1}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (iX : U.obj X ≅ X') (iY : U.obj Y ≅ Y')
    (w : U.map f ≫ iY.hom = iX.hom ≫ f') :
    (SSet.toTop.map f').hom.comp (realLiftAlong iX : C(_, _)) =
      (realLiftAlong iY : C(_, _)).comp (SSet.toTop.map f).hom := by
  ext x
  let z := (realULiftHomeo.{1, 0} X).symm x
  have h₁ := DFunLike.congr_fun (realSmallLift_natural f) x
  have h₂ := congrArg (fun a => (SSet.toTop.map a).hom z) w
  change (SSet.toTop.map (U.map f)).hom z =
    (realULiftHomeo.{1, 0} Y).symm ((SSet.toTop.map f).hom x) at h₁
  rw [toTop_map_comp_hom, toTop_map_comp_hom] at h₂
  change (SSet.toTop.map iY.hom).hom ((SSet.toTop.map (U.map f)).hom z) =
    (SSet.toTop.map f').hom ((SSet.toTop.map iX.hom).hom z) at h₂
  change (SSet.toTop.map f').hom ((SSet.toTop.map iX.hom).hom z) =
    (SSet.toTop.map iY.hom).hom ((realULiftHomeo.{1, 0} Y).symm ((SSet.toTop.map f).hom x))
  rw [← h₂, h₁]

private abbrev qIso (K : SSet.{0}) : U.obj (Q₀.obj K) ≅ Q₁.obj (U.obj K) :=
  ratCompletionULiftIso.app K

private abbrev cIso (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    U.obj ((C₀ p).obj K) ≅ (C₁ p).obj (U.obj K) :=
  (modPCompletionULiftIso p).app K

private def bIso (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    U.obj (Q₀.obj ((C₀ p).obj K)) ≅ Q₁.obj ((C₁ p).obj (U.obj K)) :=
  qIso ((C₀ p).obj K) ≪≫ Q₁.mapIso (cIso p K)

private theorem bIso_natural (p : ℕ) [Fact p.Prime] {X Y : SSet.{0}} (f : X ⟶ Y) :
    U.map (Q₀.map ((C₀ p).map f)) ≫ (bIso p Y).hom =
      (bIso p X).hom ≫ Q₁.map ((C₁ p).map (U.map f)) := by
  have hQ : U.map (Q₀.map ((C₀ p).map f)) ≫ (qIso ((C₀ p).obj Y)).hom =
    (qIso ((C₀ p).obj X)).hom ≫ Q₁.map (U.map ((C₀ p).map f)) :=
    ratCompletionULiftIso.hom.naturality ((C₀ p).map f)
  have hC : U.map ((C₀ p).map f) ≫ (cIso p Y).hom =
    (cIso p X).hom ≫ (C₁ p).map (U.map f) :=
    (modPCompletionULiftIso p).hom.naturality f
  change U.map (Q₀.map ((C₀ p).map f)) ≫
      ((qIso ((C₀ p).obj Y)).hom ≫ Q₁.map (cIso p Y).hom) =
    ((qIso ((C₀ p).obj X)).hom ≫ Q₁.map (cIso p X).hom) ≫ Q₁.map ((C₁ p).map (U.map f))
  rw [← Category.assoc, hQ, Category.assoc, ← Q₁.map_comp, hC, Q₁.map_comp, ← Category.assoc]

private abbrev arQ (K : SSet.{0}) := realLiftAlong (qIso K)
private abbrev arC (p : ℕ) [Fact p.Prime] (K : SSet.{0}) := realLiftAlong (cIso p K)
private abbrev arB (p : ℕ) [Fact p.Prime] (K : SSet.{0}) := realLiftAlong (bIso p K)
private abbrev arBase (K : SSet.{0}) := (realULiftHomeo.{1, 0} K).symm

private theorem ar_right (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    (rU p (U.obj K)).comp (arQ K : C(_, _)) = (arB p K : C(_, _)).comp (rU p K) :=
  realLiftAlong_square (Q₀.map (completionUnit p K)) (Q₁.map (completionUnit p (U.obj K)))
    (qIso K) (bIso p K) (literalArithmeticLift_right p K)

private theorem ar_left (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    (lU p (U.obj K)).comp (arC p K : C(_, _)) = (arB p K : C(_, _)).comp (lU p K) :=
  realLiftAlong_square (ratCompletionUnit ((C₀ p).obj K)) (ratCompletionUnit ((C₁ p).obj (U.obj K)))
    (cIso p K) (bIso p K) (literalArithmeticLift_left p K)

def realizedArithmeticLift (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    PUp.{0} p K ≃ₜ PUp.{1} p (U.obj K) :=
  hoPbHomeomorph (arQ K) (arB p K) (arC p K) (ar_right p K) (ar_left p K)

private theorem ar_q_natural {X Y : SSet.{0}} (f : X ⟶ Y) :
    (aUMap (U.map f)).comp (arQ X : C(_, _)) = (arQ Y : C(_, _)).comp (aUMap f) :=
  realLiftAlong_square (Q₀.map f) (Q₁.map (U.map f)) (qIso X) (qIso Y)
    (ratCompletionULiftIso.hom.naturality f)

private theorem ar_c_natural (p : ℕ) [Fact p.Prime] {X Y : SSet.{0}} (f : X ⟶ Y) :
    (cUMap p (U.map f)).comp (arC p X : C(_, _)) = (arC p Y : C(_, _)).comp (cUMap p f) :=
  realLiftAlong_square ((C₀ p).map f) ((C₁ p).map (U.map f)) (cIso p X) (cIso p Y)
    ((modPCompletionULiftIso p).hom.naturality f)

private theorem ar_b_natural (p : ℕ) [Fact p.Prime] {X Y : SSet.{0}} (f : X ⟶ Y) :
    (bUMap p (U.map f)).comp (arB p X : C(_, _)) = (arB p Y : C(_, _)).comp (bUMap p f) :=
  realLiftAlong_square (Q₀.map ((C₀ p).map f)) (Q₁.map ((C₁ p).map (U.map f)))
    (bIso p X) (bIso p Y) (bIso_natural p f)

theorem realizedArithmeticLift_natural (p : ℕ) [Fact p.Prime] {X Y : SSet.{0}} (f : X ⟶ Y) :
    (PUMap.{1} p (U.map f)).hom.comp (realizedArithmeticLift p X : C(_, _)) =
      (realizedArithmeticLift p Y : C(_, _)).comp (PUMap.{0} p f).hom := by
  change (hoPbMap (aUMap (U.map f)) (bUMap p (U.map f)) (cUMap p (U.map f))
      (rU_square (U.map f)) (lU_square (U.map f))).comp
      (hoPbHomeomorph (arQ X) (arB p X) (arC p X) (ar_right p X) (ar_left p X) : C(_, _)) =
    (hoPbHomeomorph (arQ Y) (arB p Y) (arC p Y) (ar_right p Y) (ar_left p Y) : C(_, _)).comp
      (hoPbMap (aUMap f) (bUMap p f) (cUMap p f) (rU_square f) (lU_square f))
  rw [hoPbHomeomorph_toContinuousMap, hoPbHomeomorph_toContinuousMap]
  have hr₁ : (rU p (U.obj Y)).comp ((aUMap (U.map f)).comp (arQ X : C(_, _))) =
      ((bUMap p (U.map f)).comp (arB p X : C(_, _))).comp (rU p X) := by
    rw [← ContinuousMap.comp_assoc, rU_square, ContinuousMap.comp_assoc, ar_right,
      ← ContinuousMap.comp_assoc]
  have hl₁ : (lU p (U.obj Y)).comp ((cUMap p (U.map f)).comp (arC p X : C(_, _))) =
      ((bUMap p (U.map f)).comp (arB p X : C(_, _))).comp (lU p X) := by
    rw [← ContinuousMap.comp_assoc, lU_square, ContinuousMap.comp_assoc, ar_left,
      ← ContinuousMap.comp_assoc]
  have hr₂ := (congrArg ((rU p (U.obj Y)).comp) (ar_q_natural f)).symm.trans
    (hr₁.trans (congrArg (·.comp (rU p X)) (ar_b_natural p f)))
  have hl₂ := (congrArg ((lU p (U.obj Y)).comp) (ar_c_natural p f)).symm.trans
    (hl₁.trans (congrArg (·.comp (lU p X)) (ar_b_natural p f)))
  rw [hoPbMap_comp _ _ _ _ _ _ _ _ _ _ hr₁ hl₁, hoPbMap_comp _ _ _ _ _ _ _ _ _ _ hr₂ hl₂]
  exact hoPbMap_congr (ar_q_natural f) (ar_b_natural p f) (ar_c_natural p f) _ _ _ _

end StableAdams.ArithmeticFractureSquare.ModP
