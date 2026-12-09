module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Basic
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Completion.UniverseLift.Subsingleton
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.TensorBijective
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Componentwise `𝒫_p` preserves homotopy fibre sequences

* `bij_theta`, `loc_theta`: the unit `ϑ : |K| → 𝒫_p K` is bijective after `R ⊗` on `π_{≥2}`, and `π_{≥2}(𝒫_p K)` is
  `SP p`-local (from `pU_pi`, `isLocal_PUp` via `bijective_tens_of_ext`);
* `zero_of_const`: the strict zero composites on realizations and on `𝒫_p` from `jK ≫ pK = const xB`;
* **`pU_fiber`**, **`pU_fiber_const`**: for simply connected Kan complexes of finite type, if
  `|K_F| → hofib(|K_E| → |K_B|)` is a weak equivalence then so is `𝒫_p K_F → hofib(𝒫_p K_E → 𝒫_p K_B)`.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib

variable (p : ℕ) [Fact p.Prime]

theorem bij_theta (K : SSet.{u}) [SSet.KanComplex K] (x : K _⦋0⦌)
    (h0 : Subsingleton K.π₀) (h1 : ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π K 1 y)) (hfg : ∀ i, FGπ K x i) (k : ℕ) :
    Function.Bijective (tens (SP p) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (thetaPU p K).hom
      (rfl : (thetaPU p K).hom (realPt K x) = (thetaPU p K).hom (realPt K x)))) := by
  obtain ⟨ψ, hψ⟩ := pU_pi p K x h0 h1 hfg k
  exact bijective_tens_of_ext p _ ψ hψ ((isLocalMul_iff (SP p) _).2 (isLocal_PUp p K x h0 h1 hfg k))

theorem loc_theta (K : SSet.{u}) [SSet.KanComplex K] (x : K _⦋0⦌)
    (h0 : Subsingleton K.π₀) (h1 : ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π K 1 y)) (hfg : ∀ i, FGπ K x i) (k : ℕ) :
    IsLocalMul (SP p) (HomotopyGroup (Fin (k + 2)) (PUp p K) ((thetaPU p K).hom (realPt K x))) :=
  (isLocalMul_iff (SP p) _).2 (isLocal_PUp p K x h0 h1 hfg k)

/-- **`𝒫_p` preserves homotopy fibre sequences of simply connected Kan complexes of finite type.** For Kan complexes
`K_F → K_E → K_B` (maps `jK`, `pK`) with simply connected realizations, trivial `π₀`, `π₁` and finitely generated
homotopy groups, a strict zero composite on realizations and on `𝒫_p`, and `|K_F| → hofib(|pK|)` a weak equivalence,
the comparison `𝒫_p K_F → hofib(𝒫_p K_E → 𝒫_p K_B)` is a weak equivalence. -/
theorem pU_fiber {KF KE KB : SSet.{u}} [SSet.KanComplex KF] [SSet.KanComplex KE] [SSet.KanComplex KB]
    (jK : KF ⟶ KE) (pK : KE ⟶ KB) (xF : KF _⦋0⦌) (xB : KB _⦋0⦌)
    (hF0 : Subsingleton KF.π₀) (hF1 : ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π KF 1 y)) (hFfg : ∀ i, FGπ KF xF i)
    (hE0 : Subsingleton KE.π₀) (hE1 : ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π KE 1 y))
    (hEfg : ∀ i, FGπ KE (jK.app _ xF) i)
    (hB0 : Subsingleton KB.π₀) (hB1 : ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π KB 1 y)) (hBfg : ∀ i, FGπ KB xB i)
    [SimplyConnectedSpace (SSet.toTop.obj KF)] [SimplyConnectedSpace (SSet.toTop.obj KE)]
    [SimplyConnectedSpace (SSet.toTop.obj KB)]
    (hz : ∀ z, (SSet.toTop.map pK).hom ((SSet.toTop.map jK).hom z) = realPt KB xB)
    (hz' : ∀ z, (PUMap p pK).hom ((PUMap p jK).hom z) = (thetaPU p KB).hom (realPt KB xB))
    (hfib : IsCubicalWeakEquivalence (cmp₀ (SSet.toTop.map jK).hom (SSet.toTop.map pK).hom (realPt KB xB) hz)) :
    IsCubicalWeakEquivalence (cmp' (PUMap p jK).hom (PUMap p pK).hom (thetaPU p KB).hom (realPt KB xB) hz') := by
  have := simplyConnected_PU p KF xF hF0 hF1 hFfg
  have := simplyConnected_PU p KE (jK.app _ xF) hE0 hE1 hEfg
  have := simplyConnected_PU p KB xB hB0 hB1 hBfg
  have hjb : (SSet.toTop.map jK).hom (realPt KF xF) = realPt KE (jK.app _ xF) := realMap_base jK rfl
  refine weq_cmp' (SP p) (SSet.toTop.map jK).hom (SSet.toTop.map pK).hom (PUMap p jK).hom (PUMap p pK).hom
    (thetaPU p KF).hom (thetaPU p KE).hom (thetaPU p KB).hom (realPt KB xB) (realPt KF xF) hz hz'
    (congrArg TopCat.Hom.hom (thetaPU_natural p jK)) (congrArg TopCat.Hom.hom (thetaPU_natural p pK)).symm hfib
    ?_ (bij_theta p KB xB hB0 hB1 hBfg) (bij_theta p KF xF hF0 hF1 hFfg) ?_
    (loc_theta p KB xB hB0 hB1 hBfg) (loc_theta p KF xF hF0 hF1 hFfg)
  · intro x hx k
    rw [hx, hjb]
    exact bij_theta p KE _ hE0 hE1 hEfg k
  · intro x hx k
    rw [hx, hjb]
    exact loc_theta p KE _ hE0 hE1 hEfg k

section Zero

open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS

theorem const_factor {X Y : SSet.{u}} (y : Y _⦋0⦌) :
    (SSet.const y : X ⟶ Y) = SSet.stdSimplex.isTerminalObj₀.from X ≫ SSet.const y := rfl

theorem pbU_sub (K : SSet.{u}) (h : LSub K) (v : K _⦋0⦌) : Subsingleton (PUp p K) := by
  have hQ := ratCompletion_sub K h
  have hC : LSub ((completionFunctor p).obj K) := StableAdams.ArithmeticFractureSquare.ModP.Et.dsub_tot (R := Fp.{u} p) h
  have hQC := ratCompletion_sub _ hC
  have vC : ((completionFunctor p).obj K) _⦋0⦌ := (completionUnit p K).app _ v
  have : Subsingleton (SSet.toTop.obj (ratCompletionFunctor.obj K)) :=
    real_sub _ hQ ((ratCompletionUnit K).app _ v)
  have : Subsingleton (SSet.toTop.obj ((completionFunctor p).obj K)) := real_sub _ hC vC
  have : Subsingleton (SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K))) :=
    real_sub _ hQC ((ratCompletionUnit _).app _ vC)
  exact hoPb_sub _ _

theorem lsub_pt : LSub (Δ[0] : SSet.{u}) := fun k =>
  ⟨fun a b => (SSet.stdSimplex.objEquiv).injective (Subsingleton.elim _ _)⟩

/-- **The strict zero composites from a simplicial factorization through a vertex.** -/
theorem zero_of_const {KF KE KB : SSet.{u}} [SSet.KanComplex KB] (jK : KF ⟶ KE) (pK : KE ⟶ KB) (xB : KB _⦋0⦌)
    (hc : jK ≫ pK = SSet.const xB) :
    (∀ z, (SSet.toTop.map pK).hom ((SSet.toTop.map jK).hom z) = realPt KB xB) ∧
      ∀ z, (PUMap p pK).hom ((PUMap p jK).hom z) = (thetaPU p KB).hom (realPt KB xB) := by
  let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hy : (SSet.const xB : (Δ[0] : SSet.{u}) ⟶ KB).app _ v0 = xB := by
    rw [SSet.const_app]
    change KB.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op xB = xB
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from SimplexCategory.Hom.ext _ _ (by ext i; fin_cases i; rfl)]
    simp
  have hb := realMap_base (SSet.const xB : (Δ[0] : SSet.{u}) ⟶ KB) hy
  have hsub : Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{u})) := real_sub _ lsub_pt v0
  have hP : Subsingleton (PUp p (Δ[0] : SSet.{u})) := pbU_sub p _ lsub_pt v0
  constructor
  · intro z
    have e : (SSet.toTop.map pK).hom ((SSet.toTop.map jK).hom z) = (SSet.toTop.map (jK ≫ pK)).hom z := by
      rw [Functor.map_comp]; rfl
    rw [e, hc, const_factor, Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply, ← hb]
    exact congrArg _ (Subsingleton.elim _ _)
  · intro z
    have e : (PUMap p pK).hom ((PUMap p jK).hom z) = (PUMap p (jK ≫ pK)).hom z := by
      rw [PUMap_comp]; rfl
    rw [e, hc, const_factor, PUMap_comp, TopCat.hom_comp, ContinuousMap.comp_apply, ← hb]
    have hn := congrArg (fun φ => φ.hom (realPt _ v0)) (thetaPU_natural p (SSet.const xB : (Δ[0] : SSet.{u}) ⟶ KB))
    simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at hn
    rw [hn]
    exact congrArg _ (Subsingleton.elim _ _)

end Zero

/-- **`𝒫_p` preserves homotopy fibre sequences**, from a simplicial composite through a vertex: if
`jK ≫ pK = const xB` and `|K_F| → hofib(|pK|)` is a weak equivalence, so is `𝒫_p K_F → hofib(𝒫_p pK)`. -/
theorem pU_fiber_const {KF KE KB : SSet.{u}} [SSet.KanComplex KF] [SSet.KanComplex KE] [SSet.KanComplex KB]
    (jK : KF ⟶ KE) (pK : KE ⟶ KB) (xF : KF _⦋0⦌) (xB : KB _⦋0⦌) (hc : jK ≫ pK = SSet.const xB)
    (hF0 : Subsingleton KF.π₀) (hF1 : ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π KF 1 y)) (hFfg : ∀ i, FGπ KF xF i)
    (hE0 : Subsingleton KE.π₀) (hE1 : ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π KE 1 y))
    (hEfg : ∀ i, FGπ KE (jK.app _ xF) i)
    (hB0 : Subsingleton KB.π₀) (hB1 : ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π KB 1 y)) (hBfg : ∀ i, FGπ KB xB i)
    [SimplyConnectedSpace (SSet.toTop.obj KF)] [SimplyConnectedSpace (SSet.toTop.obj KE)]
    [SimplyConnectedSpace (SSet.toTop.obj KB)]
    (hfib : IsCubicalWeakEquivalence (cmp₀ (SSet.toTop.map jK).hom (SSet.toTop.map pK).hom (realPt KB xB)
      (zero_of_const p jK pK xB hc).1)) :
    IsCubicalWeakEquivalence (cmp' (PUMap p jK).hom (PUMap p pK).hom (thetaPU p KB).hom (realPt KB xB)
      (zero_of_const p jK pK xB hc).2) :=
  pU_fiber p jK pK xF xB hF0 hF1 hFfg hE0 hE1 hEfg hB0 hB1 hBfg _ _ hfib

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
