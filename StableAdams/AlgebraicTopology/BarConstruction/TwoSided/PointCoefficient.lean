module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.ForgetfulProjection
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.Augmentation
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the projection and the case `X = *`

* `forget_natural`: the realized forgetful projection commutes with the maps induced by a
  compatible triple (equivariant bundle map, continuous homomorphism, coefficient map);
* `qZ_point_natural`: the fixed singular-diagonal comparison `q` of `B(*, H, X)` is natural;
* `baseHomeo`: for `X = *` the actual quotient-base map `E ×_H * → B`, `[e, *] ↦ π e`, is a
  homeomorphism, and under it the coefficient augmentation is the original principal-bar
  augmentation `|B(E, H, *)| → B` (`balProj_coefAug_point`).
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open scoped Simplicial

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.DerivedBar

open StableAdams.ArithmeticFractureSquare.Bar StableAdams.SimplicialSpaceRealization.BarLatch

variable {E B H X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]
  [TopologicalSpace X]

/-! ### Naturality of the projection and of the singular comparison -/

section Natural

variable {E' B' H' X' : Type u} [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace H']
  [Group H'] [TopologicalSpace X'] [ContinuousInv H] [ContinuousInv H']
  {P : PrincipalBundle E B H} {β : ContLeftAction H X}
  {P' : PrincipalBundle E' B' H'} {β' : ContLeftAction H' X'}
  (Ψ : PrincipalBundle.Hom P P') (fX : C(X, X'))
  (hfX : ∀ h x, fX (β.act h x) = β'.act (Ψ.φ h) (fX x))

/-- The induced map `B(*, H, X) → B(*, H', X')`, `(*, h, x) ↦ (*, φ h, f x)`. -/
def pointBarMap : ContArrowFunctor (pointBarCat P β) (pointBarCat P' β') :=
  StableAdams.SimplicialSpaceRealization.BarSingular.barFunctor (ptAct P) β (ptAct P') β'
    (ContinuousMap.const PUnit PUnit.unit) Ψ.φ Ψ.continuous_φ fX (fun _ _ => rfl) hfX

/-- **The projection is natural**: `|p'| ∘ |Φ, φ, f| = |φ, f| ∘ |p|` on the actual realizations. -/
theorem forget_natural :
    (StableAdams.SimplicialSpaceRealization.map (forgetMap P' β')).comp
        (StableAdams.SimplicialSpaceRealization.map (coefBarMap Ψ fX hfX).nerveMap) =
      (StableAdams.SimplicialSpaceRealization.map (pointBarMap Ψ fX hfX).nerveMap).comp
        (StableAdams.SimplicialSpaceRealization.map (forgetMap P β)) := by
  ext z
  obtain ⟨n, F, t, rfl⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective z
  rfl

/-- **The singular-diagonal comparison of `B(*, H, X)` is natural.** -/
theorem qZ_point_natural (x : |diag.obj (StableAdams.SimplicialSpaceRealization.singBis (pointBar P β))|) :
    StableAdams.SimplicialSpaceRealization.qZ (pointBar P' β')
        (SSet.toTop.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap (pointBarMap Ψ fX hfX).nerveMap)) x) =
      StableAdams.SimplicialSpaceRealization.map (pointBarMap Ψ fX hfX).nerveMap (StableAdams.SimplicialSpaceRealization.qZ (pointBar P β) x) :=
  StableAdams.SimplicialSpaceRealization.qZ_natural _ x

end Natural

/-! ### The case `X = *` -/

section Point

variable (P : PrincipalBundle E B H)

/-- `e ↦ (e, *)`, `E → E ×ₖ *`. -/
def ptIncl : C(E, kProd.{u} E PUnit.{u + 1}) :=
  haveI : IsGeneratedBy tests.{u} E := (isGeneratedBy_iff_uCompactlyGeneratedSpace E).2 P.α.cgX
  kProdLift (ContinuousMap.id E) (ContinuousMap.const E PUnit.unit)

theorem balProj_point_injective : Function.Injective (balProj P (trivLeft H)) := by
  intro y₁ y₂ h
  induction y₁ using Quot.ind with | mk q₁ => ?_
  induction y₂ using Quot.ind with | mk q₂ => ?_
  have h' : P.π (WithGeneratedByTopology.equiv q₁).1 = P.π (WithGeneratedByTopology.equiv q₂).1 := h
  obtain ⟨c, hc⟩ := P.exists_chart (P.π (WithGeneratedByTopology.equiv q₁).1)
  have hc₂ : P.π (WithGeneratedByTopology.equiv q₂).1 ∈ c.U := h' ▸ hc
  have key : ∀ (q : kProd.{u} E PUnit.{u + 1}) (hq : P.π (WithGeneratedByTopology.equiv q).1 ∈ c.U),
      (Quot.mk _ q : Bal P (trivLeft H)) = bmk (c.sec ⟨_, hq⟩) PUnit.unit := by
    intro q hq
    change bmk (WithGeneratedByTopology.equiv q).1 (WithGeneratedByTopology.equiv q).2 = _
    have e1 := c.sec_act_coord (WithGeneratedByTopology.equiv q).1 hq
    calc bmk (WithGeneratedByTopology.equiv q).1 (WithGeneratedByTopology.equiv q).2
        = bmk (P.α.act (c.sec ⟨_, hq⟩) (c.coord (WithGeneratedByTopology.equiv q).1))
            (WithGeneratedByTopology.equiv q).2 := by rw [e1]
      _ = _ := bmk_act _ _ _
  rw [key q₁ hc, key q₂ hc₂]
  congr 3

/-- The chosen inverse `b ↦ [σ(b), *]`. -/
def baseInv (b : B) : Bal P (trivLeft H) :=
  bmk ((Classical.choose (P.exists_chart b)).sec ⟨b, Classical.choose_spec (P.exists_chart b)⟩)
    PUnit.unit

theorem balProj_baseInv (b : B) : balProj P (trivLeft H) (baseInv P b) = b :=
  (Classical.choose (P.exists_chart b)).π_sec _

theorem baseInv_balProj (y : Bal P (trivLeft H)) : baseInv P (balProj P (trivLeft H) y) = y :=
  balProj_point_injective P (balProj_baseInv P _)

theorem continuous_baseInv : Continuous (baseInv P) := by
  refine continuous_iff_continuousAt.2 fun b₀ => ?_
  obtain ⟨c, hc⟩ := P.exists_chart b₀
  have hon : ContinuousOn (baseInv P) c.U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun b : c.U => (bmk (c.sec b) PUnit.unit : Bal P (trivLeft H)) :=
      continuous_quot_mk.comp ((ptIncl P).continuous.comp c.continuous_sec)
    refine hcont.congr fun b => ?_
    apply balProj_point_injective P
    rw [balProj_bmk, c.π_sec]
    exact (balProj_baseInv P b).symm
  exact hon.continuousAt (c.isOpen_U.mem_nhds hc)

/-- **For `X = *`, the actual quotient-base map `E ×_H * → B`, `[e, *] ↦ π e`, is a
homeomorphism.** -/
def baseHomeo : Bal P (trivLeft H) ≃ₜ B where
  toFun := balProj P (trivLeft H)
  invFun := baseInv P
  left_inv := baseInv_balProj P
  right_inv := balProj_baseInv P
  continuous_toFun := (balProj P (trivLeft H)).continuous
  continuous_invFun := continuous_baseInv P

variable [ContinuousInv H]

/-- **For `X = *` the coefficient augmentation is the original principal-bar augmentation**
`a : |B(E, H, *)| → B` of `P`, through the quotient-base homeomorphism. -/
theorem balProj_coefAug_point (z : StableAdams.SimplicialSpaceRealization.Q (coefBar P (trivLeft H))) :
    baseHomeo P (coefAug P (trivLeft H) z) = P.aug ((realQHomeo (bar P.α)).symm z) := by
  obtain ⟨n, F, t, rfl⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective z
  rfl

end Point

end StableAdams.ArithmeticFractureSquare.DerivedBar
