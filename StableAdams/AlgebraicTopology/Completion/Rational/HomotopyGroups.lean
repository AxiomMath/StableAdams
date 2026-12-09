module

public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.PAdicHomotopyGroups
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.Completeness
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen SSet
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-! ### Realizations are well-pointed CW-type spaces -/

lemma isClosedHEP_real (K : SSet.{u}) (q : SSet.toTop.obj K) :
    IsClosedHEP.{u} ({q} : Set (SSet.toTop.obj K)) := by
  have : T2Space (SSet.toTop.obj K) := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  let _ : Topology.CWComplex (Set.univ : Set (SSet.toTop.obj K)) :=
    StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K
  exact CWCat.isClosedHEP_singleton_univ _

lemma hasPointedCWType_real (K : SSet.{u}) (q : SSet.toTop.obj K) :
    HasPointedCWType (SSet.toTop.obj K) q := by
  have : T2Space (SSet.toTop.obj K) := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  exact CWCat.hasPointedCWType_of_cw (StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K) _

/-! ### The counit square for an adjoint map -/

section Adjoint

variable {K : SSet.{u}} [KanComplex K] (x : K _⦋0⦌) {T : TopCat.{u}} (h : SSet.toTop.obj K ⟶ T)

lemma counit_realPt_homEquiv :
    (sSetTopAdj.counit.app T).hom (realPt _ ((sSetTopAdj.homEquiv _ _ h).app _ x)) = h.hom (realPt K x) := by
  rw [← realMap_base (sSetTopAdj.homEquiv _ _ h) (x := x) rfl]
  have := sSetTopAdj.homEquiv_counit (g := sSetTopAdj.homEquiv _ _ h)
  simp only [Equiv.symm_apply_apply] at this
  exact (ConcreteCategory.congr_hom this (realPt K x)).symm

/-- **The counit square**: `π(Sing T)` of the adjoint of `h`, followed by the counit, is `h_*`
after realization. -/
lemma counit_map_homEquiv (k : ℕ) (a : KanCx.π K (k + 1) x) :
    HomotopyGroup.map (sSetTopAdj.counit.app T).hom (counit_realPt_homEquiv x h)
        (realPiMulEquiv (TopCat.toSSet.obj T) _ k (KanCx.mapπ (sSetTopAdj.homEquiv _ _ h) rfl a)) =
      HomotopyGroup.map h.hom rfl (realPiMulEquiv K x k a) := by
  rw [← realMap_realPi (sSetTopAdj.homEquiv _ _ h) rfl k a]
  rw [SimplyConnectedRComparison.map_eq_sffc01, SimplyConnectedRComparison.map_eq_sffc01,
    SimplyConnectedRComparison.map_eq_sffc01, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
  refine StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr ?_ _ _ _
  have := sSetTopAdj.homEquiv_counit (g := sSetTopAdj.homEquiv _ _ h)
  simp only [Equiv.symm_apply_apply] at this
  exact (congrArg TopCat.Hom.hom this).symm

end Adjoint

/-! ### The rationalizing map `Z → Sing L_ℚ|Z|` -/

section RatLoc

variable (Z : SSet.{u}) [KanComplex Z] (z : Z _⦋0⦌)

/-- `|Z|`, based at the realized vertex. -/
abbrev XZ : PtSp.{u} := ⟨SSet.toTop.obj Z, realPt Z z⟩

/-- `L_ℚ |Z|` as a topological space. -/
abbrev LQZ : TopCat.{u} := TopCat.of (LS.{u} SQ (XZ Z z))

/-- **The rationalizing map** `Z → Sing L_ℚ |Z|`, adjoint to `η : |Z| → L_ℚ|Z|`. -/
def ratLoc : Z ⟶ TopCat.toSSet.obj (LQZ Z z) :=
  sSetTopAdj.homEquiv _ _ (TopCat.ofHom (eta.{u} SQ (XZ Z z)))

omit [KanComplex Z] in
lemma ratLoc_eq : ratLoc Z z =
    sSetTopAdj.unit.app Z ≫ TopCat.toSSet.map (TopCat.ofHom (eta.{u} SQ (XZ Z z))) :=
  sSetTopAdj.homEquiv_unit _ _ _

variable (h0 : Subsingleton Z.π₀) (h1 : ∀ y, Subsingleton (KanCx.π Z 1 y))

include h0 h1 in
lemma simplyConnected_XZ : SimplyConnectedSpace (XZ Z z).carrier :=
  simplyConnectedSpace_realization z h0 (h1 z)

include h0 h1 in
/-- **`ratLoc` is a rational homology equivalence.** -/
theorem isRatHomologyEquiv_ratLoc : IsRatHomologyEquiv (ratLoc Z z) := by
  have := simplyConnected_XZ Z z h0 h1
  intro n
  rw [ratLoc_eq, SSet.homologyMap_comp]
  have := isRatHomologyEquiv_of_isWeakEquivalence _ (KanQuillen.isWeakEquivalence_unit Z) n
  have := eta_isRatHomologyEquiv (XZ Z z) (isClosedHEP_real Z _) (hasPointedCWType_real Z _) n
  infer_instance

include h0 h1 in
/-- **`ℚ_∞(ratLoc)` is a weak equivalence.** -/
theorem weq_ratCompletion_ratLoc :
    SSetW.IsWeakEquivalence (ratCompletionFunctor.map (ratLoc Z z)) :=
  (rat_completion_map_isWeakEquivalence _ z (isRatHomologyEquiv_ratLoc Z z h0 h1)).2

include h0 h1 in
/-- **The unit of `Sing L_ℚ|Z|` is a weak equivalence** (rational completeness). -/
theorem weq_ratCompletionUnit_LQ :
    SSetW.IsWeakEquivalence (ratCompletionUnit (TopCat.toSSet.obj (LQZ Z z))) := by
  have := simplyConnected_XZ Z z h0 h1
  obtain ⟨hsc, -, -, hloc⟩ := NilpotentLocalization.localization_values SQ (XZ Z z)
    (isClosedHEP_real Z _) (hasPointedCWType_real Z _)
  have : SimplyConnectedSpace (LQZ Z z) := hsc
  obtain ⟨g0, g1, gk⟩ := sing_hypotheses (LQZ Z z) (lsBase.{u} SQ (XZ Z z)) hloc
  exact isWeakEquivalence_ratCompletionUnit_of_ratUnitHomologyIso Killing.ratUnitHomologyIso _ _
    g0 g1 gk

/-! ### Transport helpers -/

section Transport

omit [KanComplex Z] in
lemma bijective_mapπ_transport {K L : SSet.{u}} [KanComplex K] [KanComplex L] (f : K ⟶ L) (x : K _⦋0⦌) {y : L _⦋0⦌}
    (hy : f.app _ x = y) (n : ℕ)
    (h : Function.Bijective (KanCx.mapπ (n := n) f (rfl : f.app _ x = f.app _ x))) :
    Function.Bijective (KanCx.mapπ (n := n) f hy) := by
  subst hy
  exact h

omit [KanComplex Z] in
lemma mapπ_congr_hom {K L : SSet.{u}} [KanComplex K] [KanComplex L] {φ ψ : K ⟶ L} (e : φ = ψ) {x : K _⦋0⦌} {y : L _⦋0⦌}
    (h : φ.app _ x = y) {n : ℕ} (a : KanCx.π K n x) :
    KanCx.mapπ φ h a = KanCx.mapπ ψ (e ▸ h) a := by
  subst e
  rfl

omit [KanComplex Z] in
lemma bijective_homotopyGroupMap_transport {N A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (g : C(A, B)) (a : A) {b : B} (hb : g a = b)
    (h : Function.Bijective (HomotopyGroup.map (N := N) g (rfl : g a = g a))) :
    Function.Bijective (HomotopyGroup.map (N := N) g hb) := by
  subst hb
  exact h

end Transport

/-! ### The rational homotopy groups of `ℚ_∞ Z` -/

section RatPi

variable (h0 : Subsingleton Z.π₀) (h1 : ∀ y, Subsingleton (KanCx.π Z 1 y)) (k : ℕ)

/-- The vertex `ratLoc z` of `Sing L_ℚ|Z|`. -/
abbrev yZ : (TopCat.toSSet.obj (LQZ Z z)) _⦋0⦌ := (ratLoc Z z).app _ z

lemma counit_yZ : (sSetTopAdj.counit.app (LQZ Z z)).hom (realPt _ (yZ Z z)) =
    lsBase.{u} SQ (XZ Z z) :=
  counit_realPt_homEquiv z (TopCat.ofHom (eta.{u} SQ (XZ Z z)))

/-- `π_{k+2}(Sing L_ℚ|Z|) ≅ π_{k+2}(L_ℚ|Z|)` at the base point. -/
def sigmaZ : KanCx.π (TopCat.toSSet.obj (LQZ Z z)) (k + 1 + 1) (yZ Z z) ≃*
    HomotopyGroup (Fin (k + 2)) (LS.{u} SQ (XZ Z z)) (lsBase.{u} SQ (XZ Z z)) :=
  (realPiMulEquiv _ (yZ Z z) (k + 1)).trans (MulEquiv.ofBijective
    (HomotopyGroup.mapHom (N := Fin (k + 1 + 1)) (sSetTopAdj.counit.app (LQZ Z z)).hom
      (counit_yZ Z z)) (by
      refine bijective_homotopyGroupMap_transport _ _ (counit_yZ Z z) ?_
      have := (KanQuillen.isWeakHomotopyEquivalence_counit (LQZ Z z)).2 (k + 1)
        (realPt _ (yZ Z z))
      rw [homotopyGroupMap_eq_map] at this
      exact this))

lemma sigmaZ_ratLoc (a : KanCx.π Z (k + 1 + 1) z) :
    sigmaZ Z z k (KanCx.mapπ (ratLoc Z z) rfl a) =
      HomotopyGroup.map (eta.{u} SQ (XZ Z z)) (eta_base.{u} SQ (XZ Z z))
        (realPiMulEquiv Z z (k + 1) a) :=
  counit_map_homEquiv z (TopCat.ofHom (eta.{u} SQ (XZ Z z))) (k + 1) a

include h0 h1 in
/-- **The rational homotopy groups of `ℚ_∞ Z`**: for a simply connected Kan complex `Z` (no
finiteness), the unit induces `π_{k+2}(Z, z) ⊗ ℚ ≅ π_{k+2}(ℚ_∞ Z, u z)`, `a ⊗ 1 ↦ u_* a`. -/
theorem ratPi :
    letI := kanComplex_ratCompletion Z z
    letI := commGroupOf Z z (k + 1) (mul_comm_π_kan Z z k)
    letI := commGroupOf (ratCompletion Z) ((ratCompletionUnit Z).app _ z) (k + 1)
      (mul_comm_π_kan _ _ k)
    ∃ Φ : Additive (KanCx.π Z (k + 1 + 1) z) ⊗[ℤ] ℚ ≃+
        Additive (KanCx.π (ratCompletion Z) (k + 1 + 1) ((ratCompletionUnit Z).app _ z)),
      ∀ a, Φ (a ⊗ₜ 1) = Additive.ofMul (KanCx.mapπ (ratCompletionUnit Z) rfl (Additive.toMul a)) := by
  let _ := kanComplex_ratCompletion Z z
  let _ : KanComplex (ratCompletionFunctor.obj Z) := kanComplex_ratCompletion Z z
  let Y := TopCat.toSSet.obj (LQZ Z z)
  let _ := kanComplex_ratCompletion Y (yZ Z z)
  let _ : KanComplex (ratCompletionFunctor.obj Y) := kanComplex_ratCompletion Y (yZ Z z)
  let _ := commGroupOf Z z (k + 1) (mul_comm_π_kan Z z k)
  let _ := commGroupOf (ratCompletion Z) ((ratCompletionUnit Z).app _ z) (k + 1)
    (mul_comm_π_kan _ _ k)
  let _ := commGroupOf Y (yZ Z z) (k + 1) (mul_comm_π_kan _ _ k)
  let _ := commGroupOf (ratCompletion Y) ((ratCompletionUnit Y).app _ (yZ Z z)) (k + 1)
    (mul_comm_π_kan _ _ k)
  have := simplyConnected_XZ Z z h0 h1
  let f := ratLoc Z z
  have hv : (ratCompletionFunctor.map f).app _ ((ratCompletionUnit Z).app _ z) =
      (ratCompletionUnit Y).app _ (yZ Z z) := by
    have := congrArg (fun φ => φ.app _ z) (ratCompletionUnit_naturality f)
    exact this.symm
  -- the four isomorphisms
  let ρ : Additive (KanCx.π Z (k + 1 + 1) z) ≃+ Additive (π_ (k + 2) (XZ Z z).carrier (XZ Z z).base) :=
    MulEquiv.toAdditive (realPiMulEquiv Z z (k + 1))
  let Ψ := NilpotentLocalization.piTensorEquiv SQ eQ (XZ Z z) (isClosedHEP_real Z _)
    (hasPointedCWType_real Z _) k
  let σ : Additive (KanCx.π Y (k + 1 + 1) (yZ Z z)) ≃+
      Additive (π_ (k + 2) (LS.{u} SQ (XZ Z z)) (lsBase.{u} SQ (XZ Z z))) :=
    MulEquiv.toAdditive (sigmaZ Z z k)
  let μ : Additive (KanCx.π Y (k + 1 + 1) (yZ Z z)) ≃+
      Additive (KanCx.π (ratCompletion Y) (k + 1 + 1) ((ratCompletionUnit Y).app _ (yZ Z z))) :=
    MulEquiv.toAdditive (MulEquiv.ofBijective (KanCx.mapπHom (n := k + 1) (ratCompletionUnit Y) rfl)
      (Killing.bijective_mapπ_of_isWeakEquivalence _ (weq_ratCompletionUnit_LQ Z z h0 h1) _ (k + 1)))
  let ν : Additive (KanCx.π (ratCompletion Z) (k + 1 + 1) ((ratCompletionUnit Z).app _ z)) ≃+
      Additive (KanCx.π (ratCompletion Y) (k + 1 + 1) ((ratCompletionUnit Y).app _ (yZ Z z))) :=
    MulEquiv.toAdditive (MulEquiv.ofBijective
      (KanCx.mapπHom (n := k + 1) (ratCompletionFunctor.map f) hv)
      (bijective_mapπ_transport _ _ hv (k + 1 + 1)
        (Killing.bijective_mapπ_of_isWeakEquivalence _ (weq_ratCompletion_ratLoc Z z h0 h1) _ (k + 1))))
  let Φf : Additive (KanCx.π Z (k + 1 + 1) z) ⊗[ℤ] ℚ ≃+ Additive (KanCx.π Y (k + 1 + 1) (yZ Z z)) :=
    ((ρ.toIntLinearEquiv.rTensor ℚ).toAddEquiv.trans Ψ.toAddEquiv).trans σ.symm
  have hΦf : ∀ a, Φf (a ⊗ₜ 1) = Additive.ofMul (KanCx.mapπ f rfl (Additive.toMul a)) := by
    intro a
    apply σ.injective
    refine (σ.apply_symm_apply _).trans ?_
    change NilpotentLocalization.piTensor SQ eQ (XZ Z z) k (ρ a ⊗ₜ 1) = _
    rw [NilpotentLocalization.piTensor_tmul_one]
    exact congrArg Additive.ofMul (sigmaZ_ratLoc Z z k (Additive.toMul a)).symm
  refine ⟨(Φf.trans μ).trans ν.symm, fun a => ?_⟩
  apply ν.injective
  refine (ν.apply_symm_apply _).trans ?_
  change Additive.ofMul (KanCx.mapπ (ratCompletionUnit Y) rfl (Additive.toMul (Φf (a ⊗ₜ 1)))) =
    Additive.ofMul (KanCx.mapπ (ratCompletionFunctor.map f) hv
      (KanCx.mapπ (ratCompletionUnit Z) rfl (Additive.toMul a)))
  rw [hΦf]
  refine congrArg Additive.ofMul ?_
  change KanCx.mapπ (ratCompletionUnit Y) rfl (KanCx.mapπ f rfl (Additive.toMul a)) = _
  refine (KanCx.mapπ_comp f (ratCompletionUnit Y) rfl rfl _).trans ?_
  refine (mapπ_congr_hom (ratCompletionUnit_naturality f) _ _).trans ?_
  exact (KanCx.mapπ_comp (ratCompletionUnit Z) (ratCompletionFunctor.map f) rfl hv _).symm

end RatPi

end RatLoc

end StableAdams.ArithmeticFractureSquare.ModP
