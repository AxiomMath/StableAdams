module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.Extension
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.BarEdge
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.PiZeroExtension

@[expose] public section

/-!
# Group completion on components, universe-general

Universe-general versions of `unitPi0Hom_groupCompletion` and
`pi1_nabla_one_groupCompletion`: for a special Γ-space `A : GammaSpace.{u}` the unit
`π₀ A(𝟏) →* π₀ G_A^s(𝟏)` (resp. the bar edge map `π₀ B(𝟏) → π₁ |∇(B)₁|`) is the universal monoid
homomorphism to an abelian group `G : Type u`. The
existence input is the universe-general `unitPi0Hom_extend`.
-/

open CategoryTheory Simplicial Opposite
open scoped Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
open StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion hiding HM L
open PtSSet Spectrum RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.NablaEdge
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

/-- **`unitPi0Hom_groupCompletion`**: for a special Γ-space `A`, the unit
`π₀ A(𝟏) →* π₀ G_A^s(𝟏)` is the universal monoid homomorphism to an abelian group. -/
theorem unitPi0Hom_groupCompletion (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    ∀ (G : Type u) [CommGroup G] (f : (lev (srcSp A hA) 1).π₀ →* G),
      ∃! h : (lev (gasSp A hA) 1).π₀ →* G, h.comp (unitPi0Hom A hA) = f := by
  intro G _ f
  obtain ⟨h₀, hh₀⟩ := unitPi0Hom_extend A hA G f
  refine ⟨h₀, hh₀, fun h₁ hh₁ => ?_⟩
  let B := shift A (FinPt.of 1)
  let M := gasPiZeroMulEquiv A hA
  let Φ : nG A 1 ≃* FundamentalGroup |X1 B| (vertex (x1 B)) := hgFG (rb_eq B)
  let Ψ : ((lev (gasSp A hA) 1).π₀ →* G) → (FundamentalGroup |X1 B| (vertex (x1 B)) →* G) :=
    fun h => (h.comp M.symm.toMonoidHom).comp Φ.symm.toMonoidHom
  -- the unit on a vertex, as an edge loop
  have hu : ∀ v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌,
      ∃ a, Φ (M (unitPi0Hom A hA a)) = edgeLoop (x1_unique B) (structEdge B v) := by
    intro v
    let y : (lev (srcSp A hA) 1) _⦋0⦌ := A.act smashRightInv (op ⦋0⦌) v
    refine ⟨SSet.π₀.mk y, ?_⟩
    have hv : (A.act (FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1) (op ⦋0⦌) y :
        (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌) = v := by
      change A.act _ _ (A.act _ _ v) = v
      exact (A.act_comp smashRightInv _ _ v).symm.trans
        ((congrArg (fun g => A.act g (op ⦋0⦌) v) smashRightInv_comp).trans (A.act_id _ v))
    rw [← piZeroToPiOne_eq_edgeLoop, ← hv, ← piZero_qZero_equiv_unit _ (nE_isPositiveOmega A hA 1)]
    rfl
  have hΨ : ∀ h : (lev (gasSp A hA) 1).π₀ →* G, h.comp (unitPi0Hom A hA) = f →
      ∀ e : (X1 B) _⦋1⦌, Ψ h (edgeLoop (x1_unique B) e) =
        f (Classical.choose (hu (B.act rmap (op ⦋0⦌) (src B e)))) := by
    intro h hh e
    rw [edgeLoop_eq_deg, deg_eq_structEdge]
    refine (congrArg (Ψ h) (Classical.choose_spec (hu (B.act rmap (op ⦋0⦌) (src B e)))).symm).trans ?_
    change h (M.symm (Φ.symm (Φ (M _)))) = _
    rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, ← hh]
    rfl
  have hext := pi1_hom_ext_of_edgeLoops (x1_unique B) (Ψ h₁) (Ψ h₀) fun e => by
    rw [hΨ h₁ hh₁, hΨ h₀ hh₀]
  refine MonoidHom.ext fun a => ?_
  have := congrArg (fun ψ => ψ (Φ (M a))) hext
  change h₁ (M.symm (Φ.symm (Φ (M a)))) = h₀ (M.symm (Φ.symm (Φ (M a)))) at this
  rwa [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at this

/-- **`pi1_nabla_one_groupCompletion`**: for a special Γ-space `B`, the bar edge map
`π₀ B(𝟏) → π₁(|∇(B)₁|, *)` is the universal map to an abelian group: every monoid homomorphism
`f : π₀ B(𝟏) →* G` extends uniquely to a homomorphism on `π₁`. -/
theorem pi1_nabla_one_groupCompletion (B : GammaSpace.{u}) (hB : B.IsSpecial) :
    ∀ (G : Type u) [CommGroup G] (f : (lev (srcSp B hB) 1).π₀ →* G),
      ∃! h : Additive (HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj B).E 1)|)
        ((nablaFunctor.obj B).rb 1)) →+ Additive G,
        ∀ a, h (Additive.ofMul (barEdge B a)) = Additive.ofMul (f a) := by
  intro G _ f
  -- existence
  obtain ⟨h₀, hh₀, -⟩ := unitPi0Hom_groupCompletion B hB G f
  let M := gasPiZeroMulEquiv B hB
  let P := oneIsoPi B
  let hm : HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj B).E 1)|)
      ((nablaFunctor.obj B).rb 1) →* G :=
    (h₀.comp M.symm.toMonoidHom).comp P.symm.toMonoidHom
  have hval : ∀ a, hm (barEdge B a) = f a := by
    intro a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective (X := toSSet.obj (B.obj.obj (FinPt.of 1))) a
    let y' : (toSSet.obj ((nablaFunctor.obj (shift B (FinPt.of 1))).E 0)) _⦋0⦌ :=
      B.act (oneSmash (FinPt.of 1)).inv (op ⦋0⦌) y
    let z : (lev (srcSp B hB) 1) _⦋0⦌ := B.act smashRightInv (op ⦋0⦌) y'
    have hy : B.act (oneSmash (FinPt.of 1)).hom (op ⦋0⦌) y' = y :=
      (B.act_comp _ _ _ y).symm.trans
        ((congrArg (fun g => B.act g (op ⦋0⦌) y) (oneSmash (FinPt.of 1)).inv_hom_id).trans
          (B.act_id _ y))
    have hz : B.act (FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1) (op ⦋0⦌) z = y' :=
      (B.act_comp _ _ _ y').symm.trans
        ((congrArg (fun g => B.act g (op ⦋0⦌) y') smashRightInv_comp).trans (B.act_id _ y'))
    have hzy : z = y :=
      (B.act_comp _ _ _ y).symm.trans
        ((congrArg (fun g => B.act g (op ⦋0⦌) y) oneSmash_inv_smashRightInv).trans (B.act_id _ y))
    have h1 : barEdge B (SSet.π₀.mk y) =
        P (piZeroToPiOne (nablaFunctor.obj (shift B (FinPt.of 1))) (SSet.π₀.mk y')) := by
      rw [← barEdge_oneIso, hy]
    have h2 : piZeroToPiOne (nablaFunctor.obj (shift B (FinPt.of 1))) (SSet.π₀.mk y') =
        M (unitPi0Hom B hB (SSet.π₀.mk z)) := by
      rw [gas_unit_mk, hz]
    have h3 : hm (barEdge B (SSet.π₀.mk y)) = h₀ (M.symm (P.symm (barEdge B (SSet.π₀.mk y)))) :=
      rfl
    rw [h3, h1, MulEquiv.symm_apply_apply, h2, MulEquiv.symm_apply_apply, ← hh₀, hzy]
    rfl
  refine ⟨MonoidHom.toAdditive hm, fun a => congrArg Additive.ofMul (hval a), fun h₁ hh₁ => ?_⟩
  -- uniqueness
  let Φ := hgFG (rb_eq B)
  let Ψ : (Additive (HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj B).E 1)|)
      ((nablaFunctor.obj B).rb 1)) →+ Additive G) →
      (FundamentalGroup |X1 B| (vertex (x1 B)) →* G) :=
    fun h => (MonoidHom.toAdditive.symm h).comp Φ.symm.toMonoidHom
  have hΨ : ∀ h : Additive (HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj B).E 1)|)
      ((nablaFunctor.obj B).rb 1)) →+ Additive G,
      (∀ a, h (Additive.ofMul (barEdge B a)) = Additive.ofMul (f a)) →
      ∀ e : (X1 B) _⦋1⦌, Ψ h (edgeLoop (x1_unique B) e) =
        f (SSet.π₀.mk (B.act rmap (op ⦋0⦌) (src B e))) := by
    intro h hh e
    rw [edgeLoop_eq_deg, deg_eq_structEdge]
    refine (congrArg (Ψ h) (barEdge_eq_edgeLoop B _).symm).trans ?_
    change Additive.toMul (h (Additive.ofMul (Φ.symm (Φ _)))) = _
    rw [MulEquiv.symm_apply_apply, hh]
    rfl
  have hext := pi1_hom_ext_of_edgeLoops (x1_unique B) (Ψ h₁) (Ψ (MonoidHom.toAdditive hm))
    fun e => by
      rw [hΨ h₁ hh₁, hΨ _ fun a => congrArg Additive.ofMul (hval a)]
  refine AddMonoidHom.ext fun c => ?_
  have := congrArg (fun ψ => ψ (Φ (Additive.toMul c))) hext
  change Additive.toMul (h₁ (Additive.ofMul (Φ.symm (Φ (Additive.toMul c))))) =
    Additive.toMul (MonoidHom.toAdditive hm (Additive.ofMul (Φ.symm (Φ (Additive.toMul c))))) at this
  rw [MulEquiv.symm_apply_apply] at this
  exact Additive.toMul.injective this

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
