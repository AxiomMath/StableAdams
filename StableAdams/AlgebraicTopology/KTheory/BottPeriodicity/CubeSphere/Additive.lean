module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.ReducedK0
public import StableAdams.Topology.Grassmannian.DirectSum.CoproductCommutativity
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.Telescope.HomotopyGroupColimit
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Additivity of `π_{n+2}(kuGeom) ≃ K̃⁰(Iⁿ⁺²/∂)`, and the classical `ψ^q` as a group endomorphism

* `rotFun_ilGfun_self`, `rotG_sumGinf_self`, `swapMC_homotopy_diag`: the rotation homotopy `id ≃ swapMC`
  fixes every diagonal sum `p ⊕ p`;
* `sumL f g`: the pointwise interleaved sum of two loops in `M = Σ n, G∞(n)` at `p`, a loop at `p ⊕ p`;
  `sumL_homotopic`, `sumL_transAt` (interchange with concatenation), `sumL_comm` (`g ⊕ c ≃ c ⊕ g` rel `∂`, via the
  rotation homotopy fixing `p ⊕ p`); **`sumL_mul`**: `[(g·f) ⊕ c] = [f ⊕ g]` in `π_N(M, p ⊕ p)` (Eckmann–Hilton);
* **`vectS_descend_mul`**: on the cube sphere, `[g·f] + [c] = [f] + [g]` in the geometric `VectS`;
* `telLoop`, `exists_telLoop`, **`exists_common_stage`**: two loops in the telescope at `x` are, literally, images of
  loops in `M` at a common point of a common stage (`exists_stage_genLoop_Tel`, `stgT_shIt`,
  `stgT_injective`);
* `phiT x c := kzeroTelEquivS.symm (cubeToTCls _ x c)`; `phiT_telLoop`; **`phiT_mul`**:
  `Φ(c d) + Φ(1) = Φ c + Φ d`; `subsingleton_ginf0`, **`phiT_one`**: `Φ(1) = 0` at `telPt frBase`;
* **`kuRedAddEquiv n : π_{n+2}(kuGeom) ≃+ K̃⁰(Iⁿ⁺²/∂)`** (the `kuRedEquiv`, now additive);
  **`kuPsiHom q n`**: the classical `ψ^q` on `π_{n+2}(kuGeom)` as an additive endomorphism, equal to `kuPsi`.
-/

noncomputable section

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### The rotation fixes diagonal sums -/

theorem rotFun_ilGfun_self (t : ℝ) (A : ℕ → ℕ → ℂ) : rotFun t (ilGfun A A) = ilGfun A A := by
  funext i j
  have e1 : ∀ k : ℕ, (2 * (k / 2)) % 2 = 0 := fun k => by omega
  have e2 : ∀ k : ℕ, (2 * (k / 2) + 1) % 2 = 1 := fun k => by omega
  have e3 : ∀ k : ℕ, (2 * (k / 2)) / 2 = k / 2 := fun k => by omega
  have e4 : ∀ k : ℕ, (2 * (k / 2) + 1) / 2 = k / 2 := fun k => by omega
  unfold rotFun ilGfun
  simp only [e1, e2, e3, e4, ite_true, one_ne_zero, ite_false, mul_zero, zero_mul, add_zero, zero_add]
  have h1 := cR_mul_cR_add t
  have h2 := cross_zero t
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    simp only [kap, hi, hj, ite_true, one_ne_zero, zero_ne_one, ite_false]
  · linear_combination (A (i / 2) (j / 2)) * h1
  · linear_combination (A (i / 2) (j / 2)) * h2
  · linear_combination (A (i / 2) (j / 2)) * h2
  · linear_combination (A (i / 2) (j / 2)) * h1

theorem rotG_sumGinf_self {k : ℕ} (t : ℝ) (P : Ginf k) : rotG t (sumGinf P P) = sumGinf P P :=
  Subtype.ext (rotFun_ilGfun_self t P.1)

theorem swapMC_homotopy_diag (s : I) (p : MSig) : swapMC_homotopy (s, sumMSig p p) = sumMSig p p := by
  obtain ⟨k, P⟩ := p
  exact congrArg (Sigma.mk (k + k)) (rotG_sumGinf_self (s : ℝ) P)

/-! ### Sums of loops in `M` -/

section Loops

variable {N : Type} {p : MSig}

/-- The pointwise interleaved sum of loops. -/
def sumL (f g : Ω^ N MSig p) : Ω^ N MSig (sumMSig p p) :=
  ⟨⟨fun t => sumP (f t) (g t), continuous_sumP_comp f.1 g.1⟩, fun t ht => by
    change sumP (f t) (g t) = sumMSig p p
    rw [GenLoop.boundary f t ht, GenLoop.boundary g t ht]
    rfl⟩

theorem sumL_apply (f g : Ω^ N MSig p) (t : I^N) : sumL f g t = sumP (f t) (g t) := rfl

theorem sumL_homotopic {f f' g g' : Ω^ N MSig p} (hf : GenLoop.Homotopic f f') (hg : GenLoop.Homotopic g g') :
    GenLoop.Homotopic (sumL f g) (sumL f' g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨{ toFun := fun x => sumP (F x) (G x)
           continuous_toFun := continuous_sumP_comp F.toContinuousMap G.toContinuousMap
           map_zero_left := fun t => by
             change sumP (F (0, t)) (G (0, t)) = sumP (f t) (g t)
             rw [F.apply_zero, G.apply_zero]; rfl
           map_one_left := fun t => by
             change sumP (F (1, t)) (G (1, t)) = sumP (f' t) (g' t)
             rw [F.apply_one, G.apply_one]; rfl
           prop' := fun s t ht => by
             change sumP (F (s, t)) (G (s, t)) = sumP (f t) (g t)
             rw [F.eq_fst s ht, G.eq_fst s ht]; rfl }⟩

theorem sumL_transAt [DecidableEq N] (i : N) (f g f' g' : Ω^ N MSig p) :
    sumL (GenLoop.transAt i f g) (GenLoop.transAt i f' g') =
      GenLoop.transAt i (sumL f f') (sumL g g') := by
  apply GenLoop.ext
  intro t
  rw [sumL_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

theorem sumL_comm (g : Ω^ N MSig p) : GenLoop.Homotopic (sumL g GenLoop.const) (sumL GenLoop.const g) :=
  ⟨{ toFun := fun x => swapMC_homotopy (x.1, sumL g GenLoop.const x.2)
     continuous_toFun := swapMC_homotopy.continuous.comp
       (continuous_fst.prodMk ((sumL g GenLoop.const).1.continuous.comp continuous_snd))
     map_zero_left := fun t => swapMC_homotopy.apply_zero _
     map_one_left := fun t => by
       rw [swapMC_homotopy.apply_one]
       change swapMC (sumMSig (g t) p) = sumMSig p (g t)
       exact (sumMSig_comm (g t) p).symm
     prop' := fun s t ht => by
       change swapMC_homotopy (s, sumL g GenLoop.const t) = sumL g GenLoop.const t
       rw [GenLoop.boundary _ t ht]
       exact swapMC_homotopy_diag s p }⟩

variable [DecidableEq N] [Nonempty N]

/-- The class of a generalized loop, typed in the homotopy group. -/
abbrev hcls {X : Type} [TopologicalSpace X] {x : X} (a : Ω^ N X x) : HomotopyGroup N X x := ⟦a⟧

theorem mk_mul {X : Type} [TopologicalSpace X] {x : X} (i : N) (a b : Ω^ N X x) :
    hcls a * hcls b = hcls (GenLoop.transAt i b a) :=
  HomotopyGroup.mul_spec

theorem hcls_const {X : Type} [TopologicalSpace X] {x : X} :
    hcls (GenLoop.const : Ω^ N X x) = 1 := rfl

theorem mk_transAt_const_left (i : N) (f : Ω^ N MSig p) :
    hcls (GenLoop.transAt i GenLoop.const f) = hcls f := by
  rw [← mk_mul, hcls_const, mul_one]

theorem mk_transAt_const_right (i : N) (f : Ω^ N MSig p) :
    hcls (GenLoop.transAt i f GenLoop.const) = hcls f := by
  rw [← mk_mul, hcls_const, one_mul]

/-- **Eckmann–Hilton for the interleaved sum**: `[(g·f) ⊕ c] = [f ⊕ g]`. -/
theorem sumL_mul (i : N) (f g : Ω^ N MSig p) :
    hcls (sumL (GenLoop.transAt i g f) GenLoop.const) = hcls (sumL f g) := by
  have hf : GenLoop.Homotopic f (GenLoop.transAt i GenLoop.const f) :=
    Quotient.exact (mk_transAt_const_left i f).symm
  have hg : GenLoop.Homotopic g (GenLoop.transAt i g GenLoop.const) :=
    Quotient.exact (mk_transAt_const_right i g).symm
  have hc : GenLoop.Homotopic (GenLoop.transAt i (GenLoop.const : Ω^ N MSig p) GenLoop.const) GenLoop.const :=
    Quotient.exact (mk_transAt_const_left i GenLoop.const)
  have s1 : hcls (sumL f g) = hcls (sumL f GenLoop.const) * hcls (sumL GenLoop.const g) := by
    rw [mk_mul i, ← sumL_transAt]
    exact Quotient.sound (sumL_homotopic hf hg)
  have s2 : hcls (sumL (GenLoop.transAt i g f) GenLoop.const) =
      hcls (sumL f GenLoop.const) * hcls (sumL g GenLoop.const) := by
    rw [mk_mul i, ← sumL_transAt]
    exact Quotient.sound (sumL_homotopic (GenLoop.Homotopic.refl (GenLoop.transAt i g f)) hc.symm)
  have hcm : hcls (sumL g GenLoop.const) = hcls (sumL GenLoop.const g) := Quotient.sound (sumL_comm g)
  rw [s1, s2, hcm]

end Loops

/-! ### On the cube sphere -/

theorem descendLoop_sumL {m : ℕ} {p : MSig} (f g : Ω^ (Fin m) MSig p) :
    descendLoop (sumL f g) = sumS (X := CSph m) (descendLoop f) (descendLoop g) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using Quotient.inductionOn with | h a => rfl

theorem descendLoop_const {m : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y) :
    descendLoop (GenLoop.const : Ω^ (Fin m) Y y) = ContinuousMap.const (CSph m) y := by
  refine ContinuousMap.ext fun z => ?_
  induction z using Quotient.inductionOn with | h a => rfl

/-- **`[g·f] + [c] = [f] + [g]` in the geometric `VectS` of the cube sphere.** -/
theorem vectS_descend_mul {m : ℕ} {p : MSig} (f g : Ω^ (Fin (m + 1)) MSig p) :
    (⟦descendLoop (GenLoop.transAt 0 g f)⟧ : VectS (CSph (m + 1))) + ⟦ContinuousMap.const (CSph (m + 1)) p⟧ =
      ⟦descendLoop f⟧ + ⟦descendLoop g⟧ := by
  have h := congrArg (cubeCls (Y := MSig) (m + 1)) (sumL_mul (0 : Fin (m + 1)) f g)
  change (⟦descendLoop (sumL (GenLoop.transAt 0 g f) GenLoop.const)⟧ : VectS (CSph (m + 1))) =
    ⟦descendLoop (sumL f g)⟧ at h
  rw [descendLoop_sumL, descendLoop_sumL, descendLoop_const] at h
  exact h

/-! ### Telescope loops at a common stage -/

/-- The image of a loop of `M` in the telescope. -/
def telLoop {N : Type} (a : ℕ) {p : MSig} {x : Tel} (h : stgT a p = x) (δ : Ω^ N MSig p) : Ω^ N Tel x :=
  ⟨(stgTCs a).comp δ.1, fun t ht => by
    change stgT a (δ t) = x
    rw [GenLoop.boundary δ t ht, h]⟩

theorem exists_telLoop (m : ℕ) {x : Tel} (γ : Ω^ (Fin m) Tel x) :
    ∃ (a : ℕ) (p : MSig) (h : stgT a p = x) (δ : Ω^ (Fin m) MSig p), γ = telLoop a h δ := by
  obtain ⟨a, p, δ, hp, hδ⟩ := exists_stage_genLoop_Tel m γ
  exact ⟨a, p, hp, δ, GenLoop.ext _ _ fun t => (hδ t).symm⟩

/-- **Two telescope loops come from a common stage and point.** -/
theorem exists_common_stage (m : ℕ) {x : Tel} (γ₁ γ₂ : Ω^ (Fin m) Tel x) :
    ∃ (a : ℕ) (p : MSig) (h : stgT a p = x) (δ₁ δ₂ : Ω^ (Fin m) MSig p),
      γ₁ = telLoop a h δ₁ ∧ γ₂ = telLoop a h δ₂ := by
  obtain ⟨a₁, p₁, h₁, δ₁, rfl⟩ := exists_telLoop m γ₁
  obtain ⟨a₂, p₂, h₂, δ₂, rfl⟩ := exists_telLoop m γ₂
  have k₁ : stgT (a₁ + a₂) (shiftT^[a₂] p₁) = x := (stgT_shIt a₁ p₁ a₂).trans h₁
  have k₂ : stgT (a₁ + a₂) (shiftT^[a₁] p₂) = x := by
    rw [Nat.add_comm]; exact (stgT_shIt a₂ p₂ a₁).trans h₂
  have hP : shiftT^[a₁] p₂ = shiftT^[a₂] p₁ := stgT_injective _ (k₂.trans k₁.symm)
  refine ⟨a₁ + a₂, shiftT^[a₂] p₁, k₁,
    ⟨(shItC a₂).comp δ₁.1, fun t ht => by
      change shiftT^[a₂] (δ₁ t) = _; rw [GenLoop.boundary δ₁ t ht]⟩,
    ⟨(shItC a₁).comp δ₂.1, fun t ht => by
      change shiftT^[a₁] (δ₂ t) = _; rw [GenLoop.boundary δ₂ t ht, hP]⟩, ?_, ?_⟩
  · refine GenLoop.ext _ _ fun t => ?_
    change stgT a₁ (δ₁ t) = stgT (a₁ + a₂) (shiftT^[a₂] (δ₁ t))
    exact (stgT_shIt a₁ _ a₂).symm
  · refine GenLoop.ext _ _ fun t => ?_
    change stgT a₂ (δ₂ t) = stgT (a₁ + a₂) (shiftT^[a₁] (δ₂ t))
    rw [Nat.add_comm]
    exact (stgT_shIt a₂ _ a₁).symm

theorem telLoop_apply {N : Type} (a : ℕ) {p : MSig} {x : Tel} (h : stgT a p = x) (δ : Ω^ N MSig p) (t : I^N) :
    telLoop a h δ t = stgT a (δ t) := rfl

theorem telLoop_transAt {N : Type} [DecidableEq N] (i : N) (a : ℕ) {p : MSig} {x : Tel} (h : stgT a p = x)
    (f g : Ω^ N MSig p) :
    GenLoop.transAt i (telLoop a h f) (telLoop a h g) = telLoop a h (GenLoop.transAt i f g) := by
  apply GenLoop.ext
  intro t
  rw [telLoop_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

theorem telLoop_const {N : Type} (a : ℕ) {p : MSig} {x : Tel} (h : stgT a p = x) :
    telLoop a h (GenLoop.const : Ω^ N MSig p) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => h

/-! ### The comparison map is additive -/

/-- `π_m(T, x) → K⁰(Iᵐ/∂)`. -/
def phiT (m : ℕ) (x : Tel) (c : HomotopyGroup (Fin m) Tel x) : KZeroS (CSph m) :=
  kzeroTelEquivS.symm (cubeToTCls m x c)

theorem phiT_telLoop (m a : ℕ) {p : MSig} {x : Tel} (h : stgT a p = x) (δ : Ω^ (Fin m) MSig p) :
    phiT m x (⟦telLoop a h δ⟧ : HomotopyGroup (Fin m) Tel x) = Algebra.GrothendieckAddGroup.of (⟦descendLoop δ⟧ : VectS (CSph m)) -
      Algebra.GrothendieckAddGroup.of (a • (vlineS : VectS (CSph m))) := by
  have e : cubeToTCls m x ⟦telLoop a h δ⟧ = telClassS a (⟦descendLoop δ⟧ : VectS (CSph m)) := by
    rw [cubeToTCls_mk, telClassS_mk]
    congr 1
    ext z
    induction z using Quotient.inductionOn with | h t => rfl
  unfold phiT
  rw [e, ← telCmpKS_mk_lines, ← kzeroTelEquivS_apply, Equiv.symm_apply_apply, mkKS_eq]

/-- **`Φ(c d) + Φ(1) = Φ c + Φ d`.** -/
theorem phiT_mul (m : ℕ) (x : Tel) (c d : HomotopyGroup (Fin (m + 1)) Tel x) :
    phiT (m + 1) x (c * d) + phiT (m + 1) x 1 = phiT (m + 1) x c + phiT (m + 1) x d := by
  induction c using Quotient.inductionOn with | h γ₁ => ?_
  induction d using Quotient.inductionOn with | h γ₂ => ?_
  obtain ⟨a, p, h, δ₁, δ₂, rfl, rfl⟩ := exists_common_stage (m + 1) γ₁ γ₂
  change phiT (m + 1) x (hcls (telLoop a h δ₁) * hcls (telLoop a h δ₂)) +
      phiT (m + 1) x (hcls (GenLoop.const : Ω^ (Fin (m + 1)) Tel x)) =
    phiT (m + 1) x (hcls (telLoop a h δ₁)) + phiT (m + 1) x (hcls (telLoop a h δ₂))
  rw [mk_mul (0 : Fin (m + 1)), telLoop_transAt, ← telLoop_const a h]
  simp only [hcls]
  rw [phiT_telLoop, phiT_telLoop, phiT_telLoop, phiT_telLoop, descendLoop_const]
  have hv := congrArg (Algebra.GrothendieckAddGroup.of (M := VectS (CSph (m + 1)))) (vectS_descend_mul δ₁ δ₂)
  rw [map_add, map_add] at hv
  linear_combination (exp := 1) hv

theorem subsingleton_ginf0 : Subsingleton (Ginf 0) := by
  refine ⟨fun P Q => ?_⟩
  have hz : ∀ R : Ginf 0, R.1 = fun _ _ => 0 := fun R => by
    obtain ⟨N, R', hR⟩ := R.2
    rw [← hR]
    have h0 : R'.1 = 0 := by
      have hr : R'.1.rank = 0 := R'.2.2
      have h1 : LinearMap.range R'.1.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 ((Matrix.finrank_range_mulVecLin _).trans hr)
      ext i j
      have h2 : R'.1.mulVecLin (Pi.single j 1) ∈ LinearMap.range R'.1.mulVecLin := LinearMap.mem_range_self _ _
      rw [h1, Submodule.mem_bot] at h2
      have h3 := congrFun h2 i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h3
      simpa using h3
    funext i j
    unfold padG
    split_ifs <;> simp [h0]
  exact Subtype.ext ((hz P).trans (hz Q).symm)

/-- **`Φ(1) = 0` at the telescope basepoint.** -/
theorem phiT_one (m : ℕ) : phiT (m + 1) (telPt (show FrOb from frBase)) 1 = 0 := by
  have e1 : (1 : HomotopyGroup (Fin (m + 1)) Tel (telPt (show FrOb from frBase))) =
      (⟦telLoop 0 (p := (⟨0, qInf V0⟩ : MSig)) (x := telPt (show FrOb from frBase)) rfl GenLoop.const⟧ :
        HomotopyGroup (Fin (m + 1)) Tel (telPt (show FrOb from frBase))) :=
    congrArg (fun γ => (⟦γ⟧ : HomotopyGroup (Fin (m + 1)) Tel (telPt (show FrOb from frBase))))
      (telLoop_const 0 (p := (⟨0, qInf V0⟩ : MSig)) (x := telPt (show FrOb from frBase)) rfl).symm
  rw [e1]
  refine (phiT_telLoop (m + 1) 0 (p := (⟨0, qInf V0⟩ : MSig)) (x := telPt (show FrOb from frBase)) rfl
    GenLoop.const).trans ?_
  rw [descendLoop_const, zero_nsmul, map_zero, sub_zero]
  have h0 : (⟦ContinuousMap.const (CSph (m + 1)) (⟨0, qInf V0⟩ : MSig)⟧ : VectS (CSph (m + 1))) = 0 := by
    have : (⟨0, qInf V0⟩ : MSig) = ⟨0, zeroG⟩ := congrArg (Sigma.mk 0) (subsingleton_ginf0.elim _ _)
    rw [this]
    rfl
  rw [h0, map_zero]

/-- **`Φ` is a homomorphism at the telescope basepoint.** -/
theorem phiT_mul_base (m : ℕ) (c d : HomotopyGroup (Fin (m + 1)) Tel (telPt (show FrOb from frBase))) :
    phiT (m + 1) _ (c * d) = phiT (m + 1) _ c + phiT (m + 1) _ d := by
  have h := phiT_mul m _ c d
  rwa [phiT_one, add_zero] at h

theorem kuRedEquiv_val (n : ℕ) (x : kuGeom.stableHomotopyGroup ((n : ℤ) + 2)) :
    (kuRedEquiv n x : KZeroS (CSph (n + 2))) = phiT (n + 2) _ (Additive.toMul (kuPiTel n x)) := rfl

/-- **`π_{n+2}(kuGeom) ≃+ K̃⁰(Iⁿ⁺²/∂)`.** -/
def kuRedAddEquiv (n : ℕ) : kuGeom.stableHomotopyGroup ((n : ℤ) + 2) ≃+ redK (CSph (n + 2)) where
  toEquiv := kuRedEquiv n
  map_add' x y := by
    apply Subtype.ext
    change (kuRedEquiv n (x + y) : KZeroS (CSph (n + 2))) = kuRedEquiv n x + kuRedEquiv n y
    rw [kuRedEquiv_val, kuRedEquiv_val, kuRedEquiv_val, map_add]
    exact phiT_mul_base (n + 1) _ _

theorem kuRedAddEquiv_apply (n : ℕ) (x : kuGeom.stableHomotopyGroup ((n : ℤ) + 2)) :
    kuRedAddEquiv n x = kuRedEquiv n x := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
