module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.DerivedUnit
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.MappingSpaceComparison
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.UnitOnMappingSpace
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# L3b reduced to the right-cone comparison

With `cmpR_eq_unit`, the coherent identification `Map^R_{N_hc T_E} ≅ R_{S₊} T_E(x, y)` and its
naturality, the derived unit `uE E = η_E ≫ N_hc(q)` (`T_E = Q 𝔖E`) satisfies

  `rmapPost (uE E) x y ≫ rightMapIso.hom = cmpR E x y ≫ R_{S₊}(qH E x y)`

with `qH E x y : 𝔖E(x, y) = 𝔖E(ηx, ηy) →q T_E(ηx, ηy)` the homwise unit (`SimplicialIndexBarEvaluation.SCatQ.unit`, a
weak equivalence). Hence (**`uE_t2_iff_cmpR`**) L3b is equivalent to: for every quasicategory `E`
and vertices `x, y`, the composite `cmpR E x y ≫ R_{S₊}(qH E x y)` is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
open StableAdams.SectionedFibrationClassification.CoherentMapRes (rmapPost RSpost rightMapIso KH vo)

variable (E : SSet.{u}) (x y : E _⦋0⦌)

lemma rmapPost_comp {N N' N'' : SSet.{u}} (p : N ⟶ N') (p' : N' ⟶ N'') (a b : N _⦋0⦌) :
    rmapPost (p ≫ p') a b = rmapPost p a b ≫ rmapPost p' (p.app _ a) (p.app _ b) := rfl

lemma RSpost_comp {K K' K'' : SSet.{u}} (φ : K ⟶ K') (φ' : K' ⟶ K'') :
    RSpost.{u, u} (φ ≫ φ') = RSpost.{u, u} φ ≫ RSpost.{u, u} φ' := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun g => ?_)
  exact ULift.ext (Category.assoc _ _ _).symm

lemma RSpost_id (K : SSet.{u}) : RSpost.{u, u} (𝟙 K) = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun g => ?_)
  exact ULift.ext (Category.comp_id _)

/-- The homwise unit `𝔖E(x, y) = 𝔖E(ηx, ηy) → T_E(ηx, ηy)`. -/
noncomputable def qH :
    RE E x y ⟶ KH (O := TE E) ((uE E).app (op ⦋0⦌) x) ((uE E).app (op ⦋0⦌) y) :=
  eqToHom (hKH E x y).symm ≫ (unit (RigS E)).map (vo ((eta E).app (op ⦋0⦌) x))
    (vo ((eta E).app (op ⦋0⦌) y))

lemma qH_weak : SSetW.IsWeakEquivalence (qH E x y) :=
  (SSetW.isWeakEquivalence_of_isIso _).comp (unit_weak _ _)

/-- **The derived unit on right mapping spaces is the right-cone comparison followed by
`R_{S₊}(q)`.** -/
theorem rmapPost_uE :
    rmapPost (uE E) x y ≫ (rightMapIso (x := (uE E).app (op ⦋0⦌) x)
      (y := (uE E).app (op ⦋0⦌) y)).hom = cmpR E x y ≫ RSpost.{u, u} (qH E x y) := by
  have hN := StableAdams.SectionedFibrationClassification.CoherentMapRes.rightMapIso_natural (O := RigS E) (unit (RigS E))
    (x := (eta E).app (op ⦋0⦌) x) (y := (eta E).app (op ⦋0⦌) y)
  have hC := cmpR_eq_unit E x y
  have hC' : rmapPost (eta E) x y ≫ (rightMapIso (x := (eta E).app (op ⦋0⦌) x)
      (y := (eta E).app (op ⦋0⦌) y)).hom = cmpR E x y ≫ RSpost.{u, u} (eqToHom (hKH E x y).symm) := by
    rw [hC, Category.assoc, Category.assoc, ← RSpost_comp, eqToHom_trans, eqToHom_refl, RSpost_id,
      Category.comp_id]
  change (rmapPost (eta E) x y ≫ rmapPost (DiscreteHc.hcMap (unit (RigS E))) _ _) ≫ _ = _
  exact (Category.assoc _ _ _).trans ((congrArg (rmapPost (eta E) x y ≫ ·) hN).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hC').trans
      ((Category.assoc _ _ _).trans (congrArg (cmpR E x y ≫ ·) (RSpost_comp _ _).symm)))))

/-- **L3b is equivalent to the weakness of the right-cone comparison followed by `R_{S₊}(q)`.** -/
theorem uE_t2_iff_cmpR [E.Quasicategory] :
    CET.T2 (uE E) ↔
      ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (cmpR E x y ≫ RSpost.{u, u} (qH E x y)) := by
  rw [uE_t2_iff_rmapPost]
  refine forall₂_congr fun x y => ?_
  rw [← rmapPost_uE]
  constructor
  · intro h
    exact h.comp (@SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _))
  · intro h
    exact SSetW.IsWeakEquivalence.of_comp_left (@SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)) h

/-- **L3b from the right-cone comparison.** -/
theorem uE_t2_of_cmpR [E.Quasicategory]
    (h : ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (cmpR E x y ≫ RSpost.{u, u} (qH E x y))) :
    CET.T2 (uE E) :=
  (uE_t2_iff_cmpR E).2 h

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
