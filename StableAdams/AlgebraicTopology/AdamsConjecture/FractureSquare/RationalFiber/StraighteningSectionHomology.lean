module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.WeakEquivalence
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.LadderMap
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Hurewicz.Comparison.IntegralKanComplex
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

private theorem span_commutes {C : Type*} [Category C] {X Xn M A Y Yn N B : C}
    (q : X ≅ Xn) (r : X ≅ M) (i : A ≅ M) (q' : Y ≅ Yn) (r' : Y ≅ N) (i' : B ≅ N)
    (fX : X ⟶ Y) (fXn : Xn ⟶ Yn) (fM : M ⟶ N) (fA : A ⟶ B)
    (hq : q.hom ≫ fXn = fX ≫ q'.hom) (hr : fX ≫ r'.hom = r.hom ≫ fM)
    (hi : i.hom ≫ fM = fA ≫ i'.hom) :
    fXn ≫ (q'.symm ≪≫ r' ≪≫ i'.symm).hom = (q.symm ≪≫ r ≪≫ i.symm).hom ≫ fA := by
  apply (cancel_epi q.hom).1
  apply (cancel_mono i'.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc q.hom fXn, hq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← hi]
  simpa only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hr

def weakNormalizedHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) : NH R k X ≅ NH R k Y := by
  have h := isIso_nH_of_isIso_homologyMap R k f
    (fun j => StableAdams.ArithmeticFractureSquare.ModP.isIso_homologyMap_of_weq f hf R j)
  exact asIso (nH R k f)

@[simp] theorem weakNormalizedHomologyIso_hom (R : Type u) [CommRing R] (k : ℕ)
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    (weakNormalizedHomologyIso R k f hf).hom = nH R k f := rfl

variable (R : Type u) [CommRing R] (k : ℕ) {A B D : RigSObj.{u}}
  (f₀ : A ⟶ B) (g₀ : D ⟶ B) (hg : RigSObj.IsEquiv g₀)
  (hA : ∀ n S, DSub ((A.X.sec n (zv (FinPt.of n))).obj S))
  (hB : ∀ n S, DSub ((B.X.sec n (zv (FinPt.of n))).obj S))
  (n : ℕ) (J : Vec n) (S : RS n)

def normalizedHatSourceHomologyIso :
    NH R k (((nObj f₀ g₀).X.sec n J).obj S) ≅ NH R k ((A.X.sec n J).obj S) :=
  (weakNormalizedHomologyIso R k ((nq f₀ g₀ n J).app S) (weq_nq f₀ g₀ hg hA hB n J S)).symm ≪≫
    weakNormalizedHomologyIso R k ((prM (secNat f₀ n J) (secNat g₀ n J)).app S)
      (weq_prM _ _ (objWeak_secNat hg n J) S) ≪≫
      (weakNormalizedHomologyIso R k ((iM (secNat f₀ n J)).app S) (weq_iM _ S)).symm

theorem normalizedHatSourceHomologyIso_equivariant
    (a : A ⟶ A) (b : B ⟶ B) (d : D ⟶ D)
    (sqf : a ≫ f₀ = f₀ ≫ b) (sqg : d ≫ g₀ = g₀ ≫ b) :
    nH R k ((secNat (nObjMap f₀ g₀ f₀ g₀ a b d sqf sqg) n J).app S) ≫
        (normalizedHatSourceHomologyIso R k f₀ g₀ hg hA hB n J S).hom =
      (normalizedHatSourceHomologyIso R k f₀ g₀ hg hA hB n J S).hom ≫
        nH R k ((secNat a n J).app S) := by
  have hq := congrArg (fun t => t.app S) (nq_nhatMap f₀ g₀ f₀ g₀ a b d sqf sqg n J)
  simp only [NatTrans.comp_app] at hq
  have hr := hatMap_pr f₀ g₀ f₀ g₀ a b d sqf sqg n J S
  have hi := iM_midLift (secNat f₀ n J) (secNat f₀ n J) ((secNat a n J).app S)
    ((secNat b n J).app S) (secNat_sq sqf n J S)
  apply span_commutes
    (weakNormalizedHomologyIso R k ((nq f₀ g₀ n J).app S) (weq_nq f₀ g₀ hg hA hB n J S))
    (weakNormalizedHomologyIso R k ((prM (secNat f₀ n J) (secNat g₀ n J)).app S)
      (weq_prM _ _ (objWeak_secNat hg n J) S))
    (weakNormalizedHomologyIso R k ((iM (secNat f₀ n J)).app S) (weq_iM _ S))
    _ _ _
    (nH R k ((hatMap f₀ g₀ f₀ g₀ a b d sqf sqg n J).app S)) _
    (nH R k (midLift (secNat f₀ n J) (secNat f₀ n J) ((secNat a n J).app S)
      ((secNat b n J).app S) (secNat_sq sqf n J S))) _
  · change nH R k ((nq f₀ g₀ n J).app S) ≫
        nH R k ((nhatMap f₀ g₀ f₀ g₀ a b d sqf sqg n J).app S) =
      nH R k ((hatMap f₀ g₀ f₀ g₀ a b d sqf sqg n J).app S) ≫ nH R k ((nq f₀ g₀ n J).app S)
    exact (nH_comp R k _ _).symm.trans ((congrArg (nH R k) hq).trans (nH_comp R k _ _))
  · change nH R k _ ≫ nH R k _ = nH R k _ ≫ nH R k _
    rw [← nH_comp, ← nH_comp]
    exact congrArg (nH R k) hr
  · change nH R k _ ≫ nH R k _ = nH R k _ ≫ nH R k _
    rw [← nH_comp, ← nH_comp]
    exact congrArg (nH R k) hi

end StableAdams.RankOneFiberDegree
