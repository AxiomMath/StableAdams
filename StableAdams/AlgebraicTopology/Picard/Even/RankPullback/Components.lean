module

public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Special
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.FundamentalGroup
import StableAdams.AlgebraicTopology.Picard.Even.PiZero
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseFibrant
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite TypeCat StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen
open StableAdams.SectionedFibrationClassification.BFGamma

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev discreteSSet (A : Type u) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj A

private theorem discrete_mk_injective (A : Type u) :
    Function.Injective (SSet.π₀.mk (X := discreteSSet A)) := by
  let read := SSet.π₀.lift (X := discreteSSet A) (fun x => x) (fun _ _ e =>
    e.src_eq.symm.trans e.tgt_eq)
  exact fun _ _ h => congrArg read h

/-- Components in a pullback over discrete ranks are read by the second
projection when the first rank map is already bijective on components. -/
theorem pullback_components_of_discrete {P X : SSet.{u}} {D C : Type u}
    {f : X ⟶ discreteSSet D} (g : C → D) {a : P ⟶ X} {b : P ⟶ discreteSSet C}
    (pb : IsPullback a b f ((Functor.const SimplexCategoryᵒᵖ).map (↾g)))
    (components : Function.Bijective (SSet.mapπ₀ f)) :
    Function.Bijective (SSet.mapπ₀ b) := by
  have atLevel i := pb.map (SSet.evaluation.obj i)
  have coord {i} (z : P.obj i) : f.app i (a.app i z) = g (b.app i z) :=
    ConcreteCategory.congr_hom ((atLevel i).w) z
  have edges {x y : X _⦋0⦌} (relation : SSet.π₀Rel x y) (c : C)
      (z z' : P _⦋0⦌) (zx : a.app _ z = x) (zy : a.app _ z' = y)
      (zc : b.app _ z = c) (zc' : b.app _ z' = c) :
      SSet.π₀.mk z = SSet.π₀.mk z' := by
    obtain ⟨e⟩ := relation
    have matched : f.app (op ⦋1⦌) e.edge = g c := by
      have nat := NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op e.edge
      change f.app (op ⦋0⦌) (X.δ (1 : Fin 2) e.edge) = f.app (op ⦋1⦌) e.edge at nat
      have src : X.δ (1 : Fin 2) e.edge = x := e.src_eq
      rw [← nat, src, ← zx, coord, zc]
    obtain ⟨edge, hx, hc⟩ := Types.exists_of_isPullback (atLevel (op ⦋1⦌)) e.edge c matched
    change a.app (op ⦋1⦌) edge = e.edge at hx
    change b.app (op ⦋1⦌) edge = c at hc
    have projected (i : Fin 2) :
        a.app (op ⦋0⦌) (P.δ i edge) = X.δ i e.edge := by
      exact (NatTrans.naturality_apply a (SimplexCategory.δ i).op edge).trans
        (congrArg (X.δ i) hx)
    have constant (i : Fin 2) : b.app (op ⦋0⦌) (P.δ i edge) = c :=
      (NatTrans.naturality_apply b (SimplexCategory.δ i).op edge).trans hc
    apply SSet.π₀.sound
    refine ⟨edge, Types.ext_of_isPullback (atLevel (op ⦋0⦌)) ?_ ?_,
      Types.ext_of_isPullback (atLevel (op ⦋0⦌)) ?_ ?_⟩
    · exact (projected 1).trans (e.src_eq.trans zx.symm)
    · exact (constant 1).trans zc.symm
    · exact (projected 0).trans (e.tgt_eq.trans zy.symm)
    · exact (constant 0).trans zc'.symm
  have liftConnected {x y : X _⦋0⦌} (joined : Relation.EqvGen SSet.π₀Rel x y) (c : C)
      (z z' : P _⦋0⦌) (zx : a.app _ z = x) (zy : a.app _ z' = y)
      (zc : b.app _ z = c) (zc' : b.app _ z' = c) : SSet.π₀.mk z = SSet.π₀.mk z' := by
    induction joined generalizing z z' with
    | rel x y e => exact edges e c z z' zx zy zc zc'
    | refl x =>
      exact congrArg SSet.π₀.mk
        (Types.ext_of_isPullback (atLevel (op ⦋0⦌)) (zx.trans zy.symm) (zc.trans zc'.symm))
    | symm x y _ ih => exact (ih z' z zy zx zc' zc).symm
    | trans x y t xy _ ih₁ ih₂ =>
      have eq : f.app (op ⦋0⦌) y = g c := by
        apply discrete_mk_injective
        have grade := (coord z).trans (congrArg g zc)
        exact (congrArg (SSet.mapπ₀ f) ((SSet.π₀.mk_eq_mk_iff x y).2 xy)).symm.trans
          (congrArg (fun v => SSet.π₀.mk (f.app (op ⦋0⦌) v)) zx.symm |>.trans
            (congrArg SSet.π₀.mk grade))
      obtain ⟨m, my, mc⟩ := Types.exists_of_isPullback (atLevel (op ⦋0⦌)) y c eq
      exact (ih₁ z m zx my zc mc).trans (ih₂ m z' my zy mc zc')
  constructor
  · intro x y equal
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    have rank := discrete_mk_injective C equal
    have af : SSet.π₀.mk (a.app (op ⦋0⦌) x) = SSet.π₀.mk (a.app (op ⦋0⦌) y) :=
      components.1 (congrArg SSet.π₀.mk ((coord x).trans ((congrArg g rank).trans (coord y).symm)))
    exact liftConnected ((SSet.π₀.mk_eq_mk_iff _ _).1 af) (b.app _ x) x y rfl rfl rfl rank.symm
  · intro d
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective d
    obtain ⟨x, hx⟩ := components.2 (SSet.π₀.mk (X := discreteSSet D) (g c))
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback (atLevel (op ⦋0⦌)) x c
      (discrete_mk_injective D hx)
    exact ⟨SSet.π₀.mk z, congrArg SSet.π₀.mk hz⟩

theorem strictEvenRankHalfRank_components_bijective (p : ℕ) [Fact p.Prime] :
    Function.Bijective (SSet.mapπ₀ ((evalU (FinPt.of 1)).map (strictEvenRankHalfRank p))) := by
  let evaluate := evalU (FinPt.of 1)
  let doubled := evaluate.map doubleGamma
  let Rank := StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.Vec (Additive RankGroup) (FinPt.of 1)
  let g : Rank → Rank := doubled.app (op ⦋0⦌)
  have constant : doubled = (Functor.const SimplexCategoryᵒᵖ).map (↾g) := by
    apply NatTrans.ext
    funext i
    have nat := doubled.naturality (StableAdams.ArithmeticFractureSquare.RigidReedyU.toZeroOp i)
    change 𝟙 (Rank : Type 1) ≫ doubled.app i = doubled.app (op ⦋0⦌) ≫ 𝟙 (Rank : Type 1) at nat
    exact (Category.id_comp (doubled.app i)).symm.trans
      (nat.trans (Category.comp_id (doubled.app (op ⦋0⦌))))
  have square := (IsPullback.of_hasPullback (rankGamma p) doubleGamma).map evaluate
  change IsPullback _ _ _ doubled at square
  rw [constant] at square
  exact pullback_components_of_discrete g square (rankGamma_components_bijective p)

/-- Unary components of the strict even Γ-space, with the product
induced by its actual Γ-structure. -/
def strictEvenRankComponentEquiv (p : ℕ) [Fact p.Prime] :
    (lev (srcSp (strictEvenRankGamma p) (strictEvenRankGamma_isSpecial p)) 1).π₀ ≃* RankGroup :=
  MulEquiv.ofBijective
    ((GrouplikeOmegaSpectrum.hmEval RankGroup).comp (pi0Can (strictEvenRankGamma_isSpecial p)
      (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup) (strictEvenRankHalfRank p)))
    ((Additive.toMul.bijective.comp (MonoidGamma.evalOne_bijective (Additive RankGroup))).comp
      (strictEvenRankHalfRank_components_bijective p))

theorem strictEvenRankGamma_grouplike (p : ℕ) [Fact p.Prime] :
    IsGrouplike (GrouplikeOmegaSpectrum.spB (strictEvenRankGamma p) (strictEvenRankGamma_isSpecial p)) := by
  change IsGrouplike (srcSp (strictEvenRankGamma p) (strictEvenRankGamma_isSpecial p))
  apply ParametrizedSpectrification.isGrouplike_of_pi0
  intro c
  let rank := strictEvenRankComponentEquiv p
  refine ⟨rank.symm ((rank c)⁻¹), rank.injective ?_⟩
  rw [map_mul, MulEquiv.apply_symm_apply, mul_inv_cancel, map_one]

end StableAdams.EvenPicardSpectrum.MayRectification
