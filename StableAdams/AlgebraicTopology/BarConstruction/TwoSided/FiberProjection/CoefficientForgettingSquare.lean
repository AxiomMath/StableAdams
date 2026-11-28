module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.FiberProjection.CompactlyGenerated
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.RowFibrationReplacement
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.SingularNerve
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
import StableAdams.Topology.FiberBundle.Join.Circle
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanGluing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SharpDiagonalDescent
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.FiberProjection.CGWH
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SingularSet
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SerreFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharp diagonal projection and the homotopy cartesian coefficient-forgetting square (`KBar` convention)

The sharp diagonal projection and the coefficient-forgetting square in the `KBar` convention, for the diagonal action on `F × X₀` with every label acting on
`k F` by a weak homotopy equivalence:

* `kprojBis`, `krowSharp`, `kouterHC`, **`kisSharp_singNerveMap_extraProj`**: the singular nerve map of the projection is
  sharp (sharp diagonal descent);
* `kCoefForget c`: the coefficient-forgetting corrected map `(x, g, y) ↦ (x, g, c y)` for an equivariant `c`;
* **`kisPullback_forget`**: the square of singular nerves is a strict pullback in every degree;
* **`kforget_square_hc`**: it is homotopy cartesian.
-/

open CategoryTheory Limits StableAdams.ArithmeticFractureSquare.Serre StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar.KCorr

universe u

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar.KB

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {F X₀ G Y : Type u} [TopologicalSpace F] [TopologicalSpace X₀] [TopologicalSpace G] [Monoid G]
  [TopologicalSpace Y] {αF : KRightAction F G} {α₀ : KRightAction X₀ G} {α : KRightAction (F × X₀) G}
  {β : KLeftAction G Y} (hα : ∀ p g, α.act p g = (αF.act p.1 g, α₀.act p.2 g))

abbrev kprojBis : (α.twoSidedCat β).singBisimplicial ⟶ (α₀.twoSidedCat β).singBisimplicial :=
  Functor.whiskerRight (kExtraProj (β := β) hα).functor.nerveMap TopCat.toSSet

theorem krowSharp (q : SimplexCategoryᵒᵖ) : StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.IsSharp ((kprojBis (β := β) hα).app q) :=
  isSharp_toSSet_of_isSerre ((kExtraProj (β := β) hα).functor.nerveMap.app q)
    ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerre_iff _).2 (isSerreFibration_kprojLevel (β := β) hα q.unop.len))

theorem kouterHC (hF : ∀ γ : G, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (kactC (αF := αF) γ))
    {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') : StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.OuterHC (kprojBis (β := β) hα) θ :=
  isHomotopyCartesian_toSSet_of_fibre ((kExtraProj (β := β) hα).functor.nerveMap.app q)
    ((kExtraProj (β := β) hα).functor.nerveMap.app q') ((α.twoSidedCat β).internalNerve.map θ)
    ((α₀.twoSidedCat β).internalNerve.map θ) ((kExtraProj (β := β) hα).functor.nerveMap.naturality θ).symm
    (isSerreFibration_kprojLevel hα q.unop.len) (isSerreFibration_kprojLevel hα q'.unop.len)
    (fun b => weq_kfiberMapOver hα (show SimplexCategory.mk q'.unop.len ⟶ SimplexCategory.mk q.unop.len from θ.unop)
      hF b)

/-- **The singular nerve map of the projection off the fibre factor is sharp.** -/
theorem kisSharp_singNerveMap_extraProj (hF : ∀ γ : G, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (kactC (αF := αF) γ)) :
    StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.IsSharp (kExtraProj (β := β) hα).functor.singNerveMap :=
  (StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.bisimplicial_sharp_diagonal_descent _ (krowSharp hα) (fun _ _ θ => kouterHC hα hF θ)).1

section Forget

variable {X : Type u} [TopologicalSpace X] (αX : KRightAction X G) {Y' : Type u} [TopologicalSpace Y']
  {β' : KLeftAction G Y'} (c : C(Y, Y')) (hc : ∀ g y, c (β.act g y) = β'.act g (c y))

/-- **Coefficient forgetting** `(x, g, y) ↦ (x, g, c y)`. -/
def kCoefForget : KCorrData αX β αX β' where
  φ x := x
  ψ _ g := g
  Q _ y := c y
  continuous_φ := continuous_id
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := c.continuous.comp (continuous_snd.comp continuous_kspace_val)
  endpoint _ _ := rfl
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ g y := hc g y

theorem kforget_ofLevel₂ (n : ℕ) (E : (αX.twoSidedCat β).Level n) :
    αX.ofLevel₂ β' ((kCoefForget αX c hc).functor.levelMap n E) =
      ((αX.ofLevel₂ β E).1, (αX.ofLevel₂ β E).2.1, c (αX.ofLevel₂ β E).2.2) := by
  have h := ofLevel₂_levelMap (kCoefForget αX c hc) (αX.ofLevel₂ β E).1 (αX.ofLevel₂ β E).2.1
    (αX.ofLevel₂ β E).2.2
  have e : αX.toLevel₂ β ((αX.ofLevel₂ β E).1, (αX.ofLevel₂ β E).2.1, (αX.ofLevel₂ β E).2.2) = E :=
    αX.toLevel₂_ofLevel₂ β E
  rw [e] at h
  exact h

end Forget

variable {Y' : Type u} [TopologicalSpace Y'] {β' : KLeftAction G Y'} (c : C(Y, Y'))
  (hc : ∀ g y, c (β.act g y) = β'.act g (c y))

theorem kforget_proj_comm :
    (kCoefForget α c hc).functor.comp (kExtraProj (β := β') hα).functor =
      (kExtraProj (β := β) hα).functor.comp (kCoefForget α₀ c hc).functor := rfl

theorem kforget_proj_w :
    (kCoefForget α c hc).functor.singNerveMap ≫ (kExtraProj (β := β') hα).functor.singNerveMap =
      (kExtraProj (β := β) hα).functor.singNerveMap ≫ (kCoefForget α₀ c hc).functor.singNerveMap := by
  rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_comp, kforget_proj_comm]

/-- **The coefficient-forgetting projection square is a strict pullback.** -/
theorem kisPullback_forget :
    IsPullback (kCoefForget α c hc).functor.singNerveMap (kExtraProj (β := β) hα).functor.singNerveMap
      (kExtraProj (β := β') hα).functor.singNerveMap (kCoefForget α₀ c hc).functor.singNerveMap := by
  refine StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.isPullback_of_app (kforget_proj_w hα c hc) fun Δ =>
    (Types.isPullback_iff _ _ _ _).2 ⟨congrArg (fun φ => NatTrans.app φ Δ) (kforget_proj_w hα c hc), ?_, ?_⟩
  · rintro σ σ' ⟨h1, h2⟩
    apply ((α.twoSidedCat β).internalNerve.obj Δ).toSSetObjEquivSet Δ |>.injective
    ext z
    apply klevel_ext (α := α) (β := β)
    set E := ((α.twoSidedCat β).internalNerve.obj Δ).toSSetObjEquivSet Δ σ z
    set E' := ((α.twoSidedCat β).internalNerve.obj Δ).toSSetObjEquivSet Δ σ' z
    have e1 : (kCoefForget α c hc).functor.levelMap _ E = (kCoefForget α c hc).functor.levelMap _ E' :=
      congrArg (fun s => ((α.twoSidedCat β').internalNerve.obj Δ).toSSetObjEquivSet Δ s z) h1
    have e2 : (kExtraProj (β := β) hα).functor.levelMap _ E = (kExtraProj (β := β) hα).functor.levelMap _ E' :=
      congrArg (fun s => ((α₀.twoSidedCat β).internalNerve.obj Δ).toSSetObjEquivSet Δ s z) h2
    have f1 := ((kforget_ofLevel₂ α c hc _ E).symm.trans (congrArg (α.ofLevel₂ β') e1)).trans
      (kforget_ofLevel₂ α c hc _ E')
    have f2 := ((kproj_ofLevel₂ (β := β) hα _ E).symm.trans (congrArg (α₀.ofLevel₂ β) e2)).trans
      (kproj_ofLevel₂ (β := β) hα _ E')
    have a1 : (α.ofLevel₂ β E).1 = (α.ofLevel₂ β E').1 := by
      have := congrArg Prod.fst f1; exact this
    have a2 : (α.ofLevel₂ β E).2.1 = (α.ofLevel₂ β E').2.1 := by
      have := congrArg (fun t => t.2.1) f1; exact this
    have a3 : (α.ofLevel₂ β E).2.2 = (α.ofLevel₂ β E').2.2 := by
      have := congrArg (fun t => t.2.2) f2; exact this
    exact Prod.ext a1 (Prod.ext a2 a3)
  · intro σ₁ σ₂ h
    set s₁ := ((α.twoSidedCat β').internalNerve.obj Δ).toSSetObjEquivSet Δ σ₁
    set s₂ := ((α₀.twoSidedCat β).internalNerve.obj Δ).toSSetObjEquivSet Δ σ₂
    have hz : ∀ z, α₀.ofLevel₂ β' ((kExtraProj (β := β') hα).functor.levelMap _ (s₁ z)) =
        α₀.ofLevel₂ β' ((kCoefForget α₀ c hc).functor.levelMap _ (s₂ z)) := fun z => by
      have e : (kExtraProj (β := β') hα).functor.levelMap _ (s₁ z) = (kCoefForget α₀ c hc).functor.levelMap _ (s₂ z) :=
        congrArg (fun s => ((α₀.twoSidedCat β').internalNerve.obj Δ).toSSetObjEquivSet Δ s z) h
      rw [e]
    have hz' : ∀ z, ((α.ofLevel₂ β' (s₁ z)).1.2, (α.ofLevel₂ β' (s₁ z)).2.1, (α.ofLevel₂ β' (s₁ z)).2.2) =
        ((α₀.ofLevel₂ β (s₂ z)).1, (α₀.ofLevel₂ β (s₂ z)).2.1, c (α₀.ofLevel₂ β (s₂ z)).2.2) := fun z => by
      exact ((kproj_ofLevel₂ (β := β') hα _ (s₁ z)).symm.trans (hz z)).trans (kforget_ofLevel₂ α₀ c hc _ (s₂ z))
    let t : stdSimplex ℝ (Fin (Δ.unop.len + 1)) → (F × X₀) × (Fin Δ.unop.len → G) × Y := fun z =>
      ((α.ofLevel₂ β' (s₁ z)).1, (α.ofLevel₂ β' (s₁ z)).2.1, (α₀.ofLevel₂ β (s₂ z)).2.2)
    have ht : Continuous t := by
      have c1 := (kcontinuous_ofLevel₂_plain α β' Δ.unop.len).comp s₁.continuous
      have c2 := (kcontinuous_ofLevel₂_plain α₀ β Δ.unop.len).comp s₂.continuous
      exact (continuous_fst.comp c1).prodMk ((continuous_fst.comp (continuous_snd.comp c1)).prodMk
        (continuous_snd.comp (continuous_snd.comp c2)))
    let s : C(stdSimplex ℝ (Fin (Δ.unop.len + 1)), (α.twoSidedCat β).Level Δ.unop.len) :=
      ⟨fun z => α.toLevel₂ β (t z), (α.continuous_toLevel₂ β).comp (continuous_kspace_of_compact ht)⟩
    refine ⟨(((α.twoSidedCat β).internalNerve.obj Δ).toSSetObjEquivSet Δ).symm s, ?_, ?_⟩
    · apply ((α.twoSidedCat β').internalNerve.obj Δ).toSSetObjEquivSet Δ |>.injective
      ext z
      apply klevel_ext (α := α) (β := β')
      change α.ofLevel₂ β' ((kCoefForget α c hc).functor.levelMap _ (α.toLevel₂ β (t z))) = α.ofLevel₂ β' (s₁ z)
      rw [kforget_ofLevel₂, α.ofLevel₂_toLevel₂]
      have b3 : (α.ofLevel₂ β' (s₁ z)).2.2 = c (α₀.ofLevel₂ β (s₂ z)).2.2 := by
        have := congrArg (fun r => r.2.2) (hz' z); exact this
      exact Prod.ext rfl (Prod.ext rfl b3.symm)
    · apply ((α₀.twoSidedCat β).internalNerve.obj Δ).toSSetObjEquivSet Δ |>.injective
      ext z
      apply klevel_ext₀ (α₀ := α₀) (β := β)
      change α₀.ofLevel₂ β ((kExtraProj (β := β) hα).functor.levelMap _ (α.toLevel₂ β (t z))) = α₀.ofLevel₂ β (s₂ z)
      rw [kproj_toLevel₂]
      have b1 : (α.ofLevel₂ β' (s₁ z)).1.2 = (α₀.ofLevel₂ β (s₂ z)).1 := by
        have := congrArg Prod.fst (hz' z); exact this
      have b2 : (α.ofLevel₂ β' (s₁ z)).2.1 = (α₀.ofLevel₂ β (s₂ z)).2.1 := by
        have := congrArg (fun r => r.2.1) (hz' z); exact this
      exact Prod.ext b1 (Prod.ext b2 rfl)

/-- **The coefficient-forgetting projection square is homotopy cartesian** (`KBar`). -/
theorem kforget_square_hc (hF : ∀ γ : G, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (kactC (αF := αF) γ)) :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact (kCoefForget α₀ c hc).functor.singNerveMap
      (kExtraProj (β := β') hα).functor.singNerveMap (kExtraProj (β := β) hα).functor.singNerveMap
      (kCoefForget α c hc).functor.singNerveMap (kforget_proj_w hα c hc).symm :=
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.hc_of_isPullback (kisPullback_forget hα c hc) (kisSharp_singNerveMap_extraProj hα hF) _

end StableAdams.SectionedFibrationClassification.CBar.KB
