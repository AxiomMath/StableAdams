module

public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.IntegralKillingMap
public import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Integers
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.FinitelyGenerated
import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.StableRange
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral killing tower and the `𝔽_p`-completion of simply connected Kan complexes

* `connecting_bijective_at`, **`PCAt.deloopAt`**: delooping `PCAt` along a principal fibration
  whose total space has trivial `π_{k+1}`, `π_{k+2}` (and so has its completion);
* **`PCAt.of_bij`**: `PCAt` is invariant under maps bijective on `π_{n+1}` before and after
  completion;
* the killing step for the integral killing map `intKillMap` and its killing model `KE`:
  `pcAt_step_bottom` (the bottom degree, through the Eilenberg–Mac Lane fibre `U(Ω G)`,
  `PCAll.of_conc_fg`) and `pcAt_step_up` (the upper degrees, through `kq` and the completed
  principal fibre comparison);
* **`pcAt_tower`**, **`pcAt_simplyConnected`**: for a simply connected Kan complex `B` with finitely
  generated `π_{i+2}(B, b₀)`, the unit of the actual completion induces
  `π_{k+2}(B) ⊗ ℤ_p ≅ π_{k+2}(B^∧_p)`, `a ⊗ 1 ↦ unit_* a`, for every `k`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.Affine

local notation "UU" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-- **The connecting map at one degree.** -/
theorem connecting_bijective_at {E B : SSet.{u}} (q : E ⟶ B) [Fibration q] [KanComplex E]
    [KanComplex B] (e : E _⦋0⦌) (k : ℕ) (h1 : Subsingleton (KanCx.π E (k + 1) e))
    (h2 : Subsingleton (KanCx.π E (k + 1 + 1) e)) :
    Function.Bijective (connecting q e (k + 1)) := by
  refine ⟨?_, fun y => (mapπ_ι_eq_one_iff y).1 (h1.elim _ _)⟩
  refine (injective_iff_map_eq_one (KanQuillen.connectingHom (e := e) (p := q) k)).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := (connecting_eq_one_iff x).1 hx
  rw [h2.elim z 1, KanCx.mapπ_one]

variable (p : ℕ) [hp : Fact p.Prime]

section Generic

variable {E B Ω : SSet.{u}} [KanComplex E] [KanComplex B] [KanComplex Ω] (q : E ⟶ B) [Fibration q]
  (e₀ : E _⦋0⦌) (hq : ∀ n, Function.Surjective (q.app n)) {ω₀ : Ω _⦋0⦌}
  (P : PrincipalAct q e₀ Ω ω₀)
  [KanComplex ((Cp.{u} p).obj E)] [KanComplex ((Cp.{u} p).obj B)] [KanComplex ((Cp.{u} p).obj Ω)]

include hq P in
/-- **Delooping at one degree**: as `PCAt.deloop`, with only `π_{k+1}` and `π_{k+2}` of `E` and
of `E^∧_p` trivial. -/
theorem PCAt.deloopAt (hΩ : Subsingleton Ω.π₀) (hE0 : Subsingleton E.π₀) (k : ℕ)
    (hE1 : Subsingleton (KanCx.π E (k + 1) e₀)) (hE2 : Subsingleton (KanCx.π E (k + 1 + 1) e₀))
    (hC1 : Subsingleton (KanCx.π ((Cp.{u} p).obj E) (k + 1) (vC p E e₀)))
    (hC2 : Subsingleton (KanCx.π ((Cp.{u} p).obj E) (k + 1 + 1) (vC p E e₀)))
    (hX : ∀ a b : KanCx.π Ω (k + 1) ω₀, a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj Ω) (k + 1) (vC p Ω ω₀), a * b = b * a)
    (hY : ∀ a b : KanCx.π B (k + 1 + 1) (q.app _ e₀), a * b = b * a)
    (hCY : ∀ a b : KanCx.π ((Cp.{u} p).obj B) (k + 1 + 1) (vC p B (q.app _ e₀)), a * b = b * a) :
    PCAt p Ω ω₀ k hX hC → PCAt p B (q.app _ e₀) (k + 1) hY hCY := by
  intro h
  let _ : KanComplex (Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z) := ‹KanComplex ((Cp.{u} p).obj E)›
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z) :=
    ‹KanComplex ((Cp.{u} p).obj B)›
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) Ω)) :=
    ‹KanComplex ((Cp.{u} p).obj Ω)›
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) Ω ω₀).Z) := ‹KanComplex ((Cp.{u} p).obj Ω)›
  let _ := fibration_resQTot (F := Fp.{u} p) q e₀ hq
  let eC : (Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z) _⦋0⦌ :=
    (unitAff (Fp.{u} p) E : E ⟶ Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z).app _ e₀
  have hEC1 : Subsingleton (KanCx.π (Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z) (k + 1) eC) := hC1
  have hEC2 : Subsingleton (KanCx.π (Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z) (k + 1 + 1) eC) :=
    hC2
  -- the uncompleted side
  let dU := MulEquiv.ofBijective (KanQuillen.connectingHom (p := q) (e := e₀) k)
    (connecting_bijective_at q e₀ k hE1 hE2)
  let iU := MulEquiv.ofBijective (KanCx.mapπHom (n := k) (fibInclLift P) (fibInclLift_pt P))
    (bijective_mapπ_of_eq _ _ _ (mapπ_bijective_of_iso (asIso (fibInclLift P)) (k + 1) ω₀) _
      (fibInclLift_pt P))
  -- the completed side
  have hb : (unitAff (Fp.{u} p) B : B ⟶ Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z).app _
      (q.app _ e₀) = (resQTot (F := Fp.{u} p) q e₀).app _ eC := base_eq e₀ (unitAff_square q e₀)
  let T := MulEquiv.ofBijective (KanCx.mapπHom (n := k + 1)
    (x := (unitAff (Fp.{u} p) B : B ⟶ Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z).app _
      (q.app _ e₀))
    (𝟙 (Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z)) hb)
    (Milnor.bijective_mapπ_of_eq_id _ rfl hb)
  let dC := MulEquiv.ofBijective (KanQuillen.connectingHom (p := resQTot (F := Fp.{u} p) q e₀) (e := eC) k)
    (connecting_bijective_at (resQTot (F := Fp.{u} p) q e₀) eC k hEC1 hEC2)
  let fC := MulEquiv.ofBijective (KanCx.mapπHom (n := k) (fibComp (F := Fp.{u} p) q e₀ P)
    (fibComp_unit_pt q e₀ P))
    (bijective_mapπ_of_eq _ _ _ (bijective_mapπ_of_isWeakEquivalence _
      (isWeakEquivalence_fibComp (fp_intSurj p) q e₀ hq P hΩ hE0)
      ((unitAff (Fp.{u} p) Ω : Ω ⟶ Tot.obj (resPt (R := Fp.{u} p) Ω ω₀).Z).app _ ω₀) k) _
      (fibComp_unit_pt q e₀ P))
  let _ := commGroupOf Ω ω₀ k hX
  let _ := commGroupOf ((Cp.{u} p).obj Ω) _ k hC
  let _ := commGroupOf B _ (k + 1) hY
  let _ := commGroupOf ((Cp.{u} p).obj B) _ (k + 1) hCY
  let eA : Additive (KanCx.π Ω (k + 1) ω₀) ≃+ Additive (KanCx.π B (k + 1 + 1) (q.app _ e₀)) :=
    MulEquiv.toAdditive (iU.trans dU.symm)
  let eH : Additive (KanCx.π ((Cp.{u} p).obj Ω) (k + 1) (vC p Ω ω₀)) ≃+
      Additive (KanCx.π ((Cp.{u} p).obj B) (k + 1 + 1) (vC p B (q.app _ e₀))) :=
    MulEquiv.toAdditive (fC.trans (T.trans dC).symm)
  refine Zp.IsZpComp.congr h eA eH fun a => ?_
  -- the two ladder squares
  have hsq1 : ∀ y : KanCx.π (fibre q (q.app _ e₀) : SSet.{u}) (k + 1) (fibreBase q e₀),
      ∀ b : KanCx.π B (k + 2) (q.app _ e₀), connecting q e₀ (k + 1) b = y →
      connecting (resQTot (F := Fp.{u} p) q e₀) eC (k + 1)
        (KanCx.mapπ (𝟙 _) hb (KanCx.mapπ (unitAff (Fp.{u} p) B :
          B ⟶ Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z) rfl b)) =
      KanCx.mapπ (unitFibreMap (F := Fp.{u} p) q e₀) (fibreMap_app_fibreBase _) y := by
    rintro y b rfl
    refine Eq.trans ?_ (mapπ_fibreMap_connecting
      (E' := Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z)
      (B' := Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z)
      (p' := resQTot (F := Fp.{u} p) q e₀) (unitAff_square (F := Fp.{u} p) q e₀) b).symm
    exact congrArg (connecting (resQTot (F := Fp.{u} p) q e₀) eC (k + 1))
      ((KanCx.mapπ_comp (unitAff (Fp.{u} p) B :
        B ⟶ Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z) _ rfl hb b).trans
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (Category.comp_id _) _ _ b))
  have hsq2 : KanCx.mapπ (unitFibreMap (F := Fp.{u} p) q e₀) (fibreMap_app_fibreBase _)
      (KanCx.mapπ (fibInclLift P) (fibInclLift_pt P) (Additive.toMul a)) =
      KanCx.mapπ (fibComp (F := Fp.{u} p) q e₀ P) (fibComp_unit_pt q e₀ P)
        (KanCx.mapπ (unitAff (Fp.{u} p) Ω : Ω ⟶ Tot.obj (resPt (R := Fp.{u} p) Ω ω₀).Z) rfl
          (Additive.toMul a)) := by
    rw [KanCx.mapπ_comp, KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (unitAff_fibComp (F := Fp.{u} p) q e₀ P).symm _ _ _
  change Additive.ofMul (KanCx.mapπ (unitC p B) rfl (dU.symm (iU (Additive.toMul a)))) =
    Additive.ofMul ((T.trans dC).symm (fC (KanCx.mapπ (unitC p Ω) rfl (Additive.toMul a))))
  congr 1
  apply (T.trans dC).injective
  rw [MulEquiv.apply_symm_apply]
  change connecting (resQTot (F := Fp.{u} p) q e₀) eC (k + 1)
    (KanCx.mapπ (𝟙 _) hb (KanCx.mapπ (unitC p B) rfl (dU.symm (iU (Additive.toMul a))))) = _
  exact (hsq1 (iU (Additive.toMul a)) (dU.symm (iU (Additive.toMul a)))
    (dU.apply_symm_apply (iU (Additive.toMul a)))).trans hsq2

end Generic

section Bij

open StableAdams.ArithmeticFractureSquare.BKCoefficient

/-- **`PCAt` is invariant under maps bijective on `π_{n+1}` before and after completion.** -/
theorem PCAt.of_bij {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    [KanComplex ((Cp.{u} p).obj X)] [KanComplex ((Cp.{u} p).obj Y)]
    (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ)
    (hb1 : Function.Bijective (KanCx.mapπ (n := n + 1) f (rfl : f.app _ x = f.app _ x)))
    (hb2 : Function.Bijective (KanCx.mapπ (n := n + 1) ((Cp.{u} p).map f)
      (unitAff_naturality_app p f x)))
    (hX : ∀ a b : KanCx.π X (n + 1) x, a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x),
      a * b = b * a)
    (hY : ∀ a b : KanCx.π Y (n + 1) (f.app _ x), a * b = b * a)
    (hCY : ∀ a b : KanCx.π ((Cp.{u} p).obj Y) (n + 1) (vC p Y (f.app _ x)),
      a * b = b * a) :
    PCAt p X x n hX hC ↔ PCAt p Y (f.app _ x) n hY hCY := by
  let _ := commGroupOf X x n hX
  let _ := commGroupOf ((Cp.{u} p).obj X) _ n hC
  let _ := commGroupOf Y _ n hY
  let _ := commGroupOf ((Cp.{u} p).obj Y) _ n hCY
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) X)) :=
    ‹KanComplex ((Cp.{u} p).obj X)›
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) Y)) :=
    ‹KanComplex ((Cp.{u} p).obj Y)›
  let e1 : Additive (KanCx.π X (n + 1) x) ≃+ Additive (KanCx.π Y (n + 1) (f.app _ x)) :=
    { toFun := fun a => Additive.ofMul (KanCx.mapπ f rfl (Additive.toMul a))
      invFun := fun b => Additive.ofMul ((MulEquiv.ofBijective (KanCx.mapπHom f rfl) hb1).symm
        (Additive.toMul b))
      left_inv := fun a => (MulEquiv.ofBijective (KanCx.mapπHom f rfl) hb1).symm_apply_apply _
      right_inv := fun b => (MulEquiv.ofBijective (KanCx.mapπHom f rfl) hb1).apply_symm_apply _
      map_add' := fun _ _ => (KanCx.mapπHom f rfl).map_mul _ _ }
  let e2 : Additive (KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x)) ≃+
      Additive (KanCx.π ((Cp.{u} p).obj Y) (n + 1) (vC p Y (f.app _ x))) :=
    { toFun := fun a => Additive.ofMul (KanCx.mapπ _ (unitAff_naturality_app p f x)
        (Additive.toMul a))
      invFun := fun b => Additive.ofMul ((MulEquiv.ofBijective
        (KanCx.mapπHom _ (unitAff_naturality_app p f x)) hb2).symm (Additive.toMul b))
      left_inv := fun a => (MulEquiv.ofBijective
        (KanCx.mapπHom _ (unitAff_naturality_app p f x)) hb2).symm_apply_apply _
      right_inv := fun b => (MulEquiv.ofBijective
        (KanCx.mapπHom _ (unitAff_naturality_app p f x)) hb2).apply_symm_apply _
      map_add' := fun _ _ => (KanCx.mapπHom _ (unitAff_naturality_app p f x)).map_mul _ _ }
  have hsq : ∀ a : KanCx.π X (n + 1) x, KanCx.mapπ (unitC p Y) rfl (KanCx.mapπ f rfl a) =
      KanCx.mapπ ((Cp.{u} p).map f) (unitAff_naturality_app p f x)
        (KanCx.mapπ (unitC p X) rfl a) := fun a => by
    rw [KanCx.mapπ_comp, KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (unitAff_naturality (Fp.{u} p) f) _ _ a
  constructor
  · intro h
    exact Zp.IsZpComp.congr h e1 e2 fun a => hsq (Additive.toMul a)
  · intro h
    refine Zp.IsZpComp.congr h e1.symm e2.symm fun b => ?_
    obtain ⟨a, rfl⟩ := e1.surjective b
    rw [AddEquiv.symm_apply_apply]
    apply e2.injective
    rw [AddEquiv.apply_symm_apply]
    exact (hsq (Additive.toMul a)).symm

end Bij

/-! ### One killing step -/

/-- **Finite generation of `π_{k+2}(B, b₀)`.** -/
def FGπ (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌) (k : ℕ) : Prop :=
  letI := commGroupOf B b₀ (k + 1) (mul_comm_π_kan B b₀ k)
  Module.Finite ℤ (Additive (KanCx.π B (k + 1 + 1) b₀))

section Step

variable {B : SSet.{u}} [KanComplex B] (b₀ : B _⦋0⦌) (n : ℕ) (h0 : Subsingleton B.π₀)
  (hc : ∀ j < n + 1, ∀ y : B _⦋0⦌, Subsingleton (KanCx.π B (j + 1) y))

include b₀ h0 hc in
lemma kG_conc' : ∀ j, j ≠ n + 2 → Subsingleton ((moore (intKG B (n + 2))).homology j) := fun j hj =>
  kG_conc B (n + 2) (fun k hk => subsingleton_moore_V_of_conn Circle.Zl.{u} B b₀ (n + 1) h0 hc k
    (by omega)) j hj

include b₀ h0 hc in
lemma kG_fib : Fibration (kPq (intKG B (n + 2))) :=
  fibration_Pq (kG_conc' b₀ n h0 hc 0 (by omega))

include b₀ h0 hc in
/-- The loop module of the killing step is concentrated in degree `n + 1`. -/
lemma kΩ_conc : ∀ j, j ≠ n + 1 → Subsingleton ((moore (ΩN (intKG B (n + 2)))).homology j) := by
  intro j hj
  have hG := kG_conc' b₀ n h0 hc
  rcases j with _ | j
  · have := subsingleton_π₀_OG (intKG B (n + 2)) (hG 0 (by omega)) (hG 1 (by omega))
    exact (piZeroEquiv _).symm.subsingleton
  · have := hG (j + 2) (by omega)
    exact (loopShiftIso (intKG B (n + 2)) (hG 0 (by omega)) j).toLinearEquiv.toEquiv.symm.subsingleton

include b₀ h0 hc in
/-- `H_{n+1}(N Ω G) ≃+ π_{n+2}(B)` for the killing module `G`. -/
lemma kΩ_finite (hfg : FGπ B b₀ n) :
    Module.Finite Circle.Zl.{u} ((moore (ΩN (intKG B (n + 2)))).homology (n + 1)) := by
  have hG := kG_conc' b₀ n h0 hc
  have hf := bijective_mapπ_intKillMap B b₀ n h0 hc
  let _ := commGroupOf B b₀ (n + 1) (mul_comm_π_kan B b₀ n)
  let G := intKG B (n + 2)
  let e1 : (moore (ΩN G)).homology (n + 1) ≃+ (moore G).homology (n + 2) :=
    (loopShiftIso G (hG 0 (by omega)) n).toLinearEquiv.symm.toAddEquiv
  let e2 : (moore G).homology (n + 2) ≃+ Additive (KanCx.π (UU G) (n + 1 + 1)
      ((intKillMap B b₀ (n + 2)).app _ b₀)) :=
    (MulEquiv.toAdditiveLeft (vertexMulEquiv G (n + 1) ((intKillMap B b₀ (n + 2)).app _ b₀))).symm
  let e3 : Additive (KanCx.π (UU G) (n + 1 + 1) ((intKillMap B b₀ (n + 2)).app _ b₀)) ≃+
      Additive (KanCx.π B (n + 1 + 1) b₀) :=
    MulEquiv.toAdditive (MulEquiv.ofBijective (KanCx.mapπHom (n := n + 1)
      (intKillMap B b₀ (n + 2)) rfl) hf).symm
  have : Module.Finite ℤ (Additive (KanCx.π B (n + 1 + 1) b₀)) := hfg
  have : Module.Finite ℤ ((moore (ΩN G)).homology (n + 1)) :=
    Module.Finite.equiv ((e1.trans (e2.trans e3)).symm.toIntLinearEquiv)
  exact Module.Finite.of_restrictScalars_finite ℤ Circle.Zl.{u} _

include b₀ h0 hc in
/-- `PCAll` for the loop module of the killing step. -/
lemma pcAll_kΩ (hfg : FGπ B b₀ n) :
    PCAll p (ΩN (intKG B (n + 2))) :=
  have := kΩ_finite b₀ n h0 hc hfg
  PCAll.of_conc_fg p (ΩN (intKG B (n + 2))) n (kΩ_conc b₀ n h0 hc)

include b₀ h0 hc in
/-- **The bottom degree of a killing step**: `PCAt` for `B` on `π_{n+2}`. -/
theorem pcAt_step_bottom (hfg : FGπ B b₀ n) [KanComplex ((Cp.{u} p).obj B)] :
    PCAt p B b₀ (n + 1) (mul_comm_π_kan B b₀ n) (mul_comm_π_kan _ _ n) := by
  let f := intKillMap B b₀ (n + 2)
  let G := intKG B (n + 2)
  have hG := kG_conc' b₀ n h0 hc
  have _ := kG_fib b₀ n h0 hc
  have hf := bijective_mapπ_intKillMap B b₀ n h0 hc
  have hG0 : Subsingleton ((moore G).homology 0) := hG 0 (by omega)
  let e₀ := kpt n hG f b₀
  let _ : KanComplex ((Cp.{u} p).obj (KE f)) := kanComplex_affineCompletion (Fp.{u} p) (KE f) e₀
  have hΩ : Subsingleton (UU (ΩN G)).π₀ := subsingleton_π₀_OG G hG0 (hG 1 (by omega))
  have hE0 := kE_connected n hG f b₀ h0
  have hEb : ∀ j < n + 2, Subsingleton (KanCx.π (KE f) (j + 1) e₀) := fun j hj =>
    subsingleton_π_kE n hG f b₀ (fun j hj => hc j hj b₀) hf j (by omega)
  have hEall : ∀ j < n + 2, ∀ x, Subsingleton (KanCx.π (KE f) (j + 1) x) := fun j hj x =>
    subsingleton_π_of_basepoint hE0 e₀ x j (hEb j hj)
  have hCE := completion_conn p (KE f) e₀ (n + 2) hE0 hEall
  have pΩ := pcAll_kΩ p b₀ n h0 hc hfg
  exact PCAt.deloopAt p (kq f) e₀ (kq_surjective f hG0) (kPrincipal f hG0 b₀) hΩ hE0 n
    (hEb n (by omega)) (hEb (n + 1) (by omega)) (hCE.2 n (by omega) _) (hCE.2 (n + 1) (by omega) _)
    _ _ _ _ (pΩ n)

set_option maxHeartbeats 2000000 in
include b₀ h0 hc in
/-- **The upper degrees of a killing step**: `PCAt` for the killing model gives `PCAt` for `B`
on `π_{j+2}`, `j ≥ n + 1`. -/
theorem pcAt_step_up (hfg : FGπ B b₀ n) [KanComplex ((Cp.{u} p).obj B)] (j : ℕ) (hj : n + 1 ≤ j) :
    letI := kG_fib b₀ n h0 hc
    letI : KanComplex ((Cp.{u} p).obj (KE (intKillMap B b₀ (n + 2)))) :=
      kanComplex_affineCompletion (Fp.{u} p) _ (kpt n (kG_conc' b₀ n h0 hc) (intKillMap B b₀ (n + 2)) b₀)
    PCAt p (KE (intKillMap B b₀ (n + 2))) (kpt n (kG_conc' b₀ n h0 hc) (intKillMap B b₀ (n + 2)) b₀)
      (j + 1) (mul_comm_π_kan _ _ j) (mul_comm_π_kan _ _ j) →
    PCAt p B b₀ (j + 1) (mul_comm_π_kan B b₀ j) (mul_comm_π_kan _ _ j) := by
  intro h
  let f := intKillMap B b₀ (n + 2)
  let G := intKG B (n + 2)
  have hG := kG_conc' b₀ n h0 hc
  have _ := kG_fib b₀ n h0 hc
  have hG0 : Subsingleton ((moore G).homology 0) := hG 0 (by omega)
  let e₀ := kpt n hG f b₀
  let _ : KanComplex ((Cp.{u} p).obj (KE f)) := kanComplex_affineCompletion (Fp.{u} p) (KE f) e₀
  let P := kPrincipal f hG0 b₀
  have hq := kq_surjective f hG0
  have hΩ : Subsingleton (UU (ΩN G)).π₀ := subsingleton_π₀_OG G hG0 (hG 1 (by omega))
  have hE0 := kE_connected n hG f b₀ h0
  have pΩ := pcAll_kΩ p b₀ n h0 hc hfg
  have hΩc := kΩ_conc b₀ n h0 hc
  -- the uncompleted bijectivity
  have hb1 : Function.Bijective (KanCx.mapπ (n := j + 1 + 1) (kq f) rfl :
      KanCx.π (KE f) (j + 1 + 1) e₀ → KanCx.π B (j + 1 + 1) ((kq f).app _ e₀)) := by
    obtain ⟨t, rfl⟩ : ∃ t, j = t + n + 1 := ⟨j - n - 1, by omega⟩
    exact bijective_mapπ_kq n hG f b₀ t
  -- the completed bijectivity
  let _ : KanComplex (Tot.obj (RCech (Fp.{u} p) 0 (Eov (kq f) e₀)).Z) :=
    kanComplex_affineCompletion (Fp.{u} p) (KE f) e₀
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) B ((kq f).app _ e₀)).Z) :=
    ‹KanComplex ((Cp.{u} p).obj B)›
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) (UU (ΩN G)) (zeroV (ΩN G))).Z) :=
    kanComplex_CpUU p (ΩN G)
  let _ := fibration_resQTot (F := Fp.{u} p) (kq f) e₀ hq
  let eC : (Tot.obj (RCech (Fp.{u} p) 0 (Eov (kq f) e₀)).Z) _⦋0⦌ :=
    (unitAff (Fp.{u} p) (KE f) : KE f ⟶ Tot.obj (RCech (Fp.{u} p) 0 (Eov (kq f) e₀)).Z).app _ e₀
  let Rq := resQTot (F := Fp.{u} p) (kq f) e₀
  have hW := isWeakEquivalence_fibComp (fp_intSurj p) (kq f) e₀ hq P hΩ hE0
  have hb : (unitAff (Fp.{u} p) B : B ⟶ Tot.obj (resPt (R := Fp.{u} p) B
      ((kq f).app _ e₀)).Z).app _ ((kq f).app _ e₀) = Rq.app _ eC :=
    base_eq e₀ (unitAff_square (F := Fp.{u} p) (kq f) e₀)
  have hFC : ∀ i, i ≠ n → Subsingleton (KanCx.π (fibre Rq (Rq.app _ eC) : SSet.{u}) (i + 1)
      (fibreBase Rq eC)) := by
    intro i hi
    have h1 := bijective_mapπ_of_eq _ _ _ (bijective_mapπ_of_isWeakEquivalence _ hW
      ((unitAff (Fp.{u} p) (UU (ΩN G)) : UU (ΩN G) ⟶
        Tot.obj (resPt (R := Fp.{u} p) (UU (ΩN G)) (zeroV _)).Z).app _ (zeroV _)) i) _
      (fibComp_unit_pt (kq f) e₀ P)
    have : Subsingleton (KanCx.π (Tot.obj (resPt (R := Fp.{u} p) (UU (ΩN G))
        (zeroV (ΩN G))).Z) (i + 1) ((unitAff (Fp.{u} p) (UU (ΩN G)) : UU (ΩN G) ⟶
          Tot.obj (resPt (R := Fp.{u} p) (UU (ΩN G)) (zeroV _)).Z).app _ (zeroV _))) :=
      subsingleton_πC_of_pcAll p pΩ i (Killing.subsingleton_π_U_of _ i (hΩc (i + 1) (by omega)) _)
    exact h1.2.subsingleton
  have hRq := bijective_mapπ_of_fibre Rq eC j (hFC (j + 1) (by omega)) (hFC j (by omega))
  have hT := Milnor.bijective_mapπ_of_eq_id (n := j + 1 + 1)
    (𝟙 (Tot.obj (resPt (R := Fp.{u} p) B ((kq f).app _ e₀)).Z)) rfl hb.symm
  have hβ'eq : ∀ y : KanCx.π ((Cp.{u} p).obj (KE f)) (j + 1 + 1) (vC p _ e₀),
      KanCx.mapπ ((Cp.{u} p).map (kq f)) (unitAff_naturality_app p (kq f) e₀) y =
      KanCx.mapπ (𝟙 _) hb.symm (KanCx.mapπ Rq rfl y) := fun y =>
    (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (Category.comp_id _).symm _ _ y).trans
      (KanCx.mapπ_comp Rq (𝟙 _) rfl hb.symm y).symm
  have hb2 : Function.Bijective (KanCx.mapπ (n := j + 1 + 1) ((Cp.{u} p).map (kq f))
      (unitAff_naturality_app p (kq f) e₀)) := by
    rw [show (KanCx.mapπ (n := j + 1 + 1) ((Cp.{u} p).map (kq f))
      (unitAff_naturality_app p (kq f) e₀)) = _ from funext hβ'eq]
    exact hT.comp hRq
  exact (PCAt.of_bij p (kq f) e₀ (j + 1) hb1 hb2 _ _ _ _).1 h

end Step

/-! ### The tower -/

section Tower

omit hp in
/-- Finite generation transfers along a bijection on `π_{i+2}`. -/
lemma FGπ.of_bij {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (x : X _⦋0⦌) (i : ℕ)
    (hb : Function.Bijective (KanCx.mapπ (n := i + 1 + 1) f (rfl : f.app _ x = f.app _ x)))
    (h : FGπ Y (f.app _ x) i) : FGπ X x i := by
  let _ := commGroupOf X x (i + 1) (mul_comm_π_kan X x i)
  let _ := commGroupOf Y (f.app _ x) (i + 1) (mul_comm_π_kan Y (f.app _ x) i)
  have : Module.Finite ℤ (Additive (KanCx.π Y (i + 1 + 1) (f.app _ x))) := h
  let e : Additive (KanCx.π X (i + 1 + 1) x) ≃+ Additive (KanCx.π Y (i + 1 + 1) (f.app _ x)) :=
    MulEquiv.toAdditive (MulEquiv.ofBijective (KanCx.mapπHom (n := i + 1) f rfl) hb)
  exact Module.Finite.equiv e.symm.toIntLinearEquiv

omit hp in
lemma FGπ.of_subsingleton {X : SSet.{u}} [KanComplex X] (x : X _⦋0⦌) (i : ℕ)
    (h : Subsingleton (KanCx.π X (i + 1 + 1) x)) : FGπ X x i := by
  let _ := commGroupOf X x (i + 1) (mul_comm_π_kan X x i)
  have : Subsingleton (Additive (KanCx.π X (i + 1 + 1) x)) := h
  have : Finite (Additive (KanCx.π X (i + 1 + 1) x)) := Finite.of_subsingleton
  exact Module.Finite.of_finite

/-- **The killing tower**: for a Kan complex with one component, `π_{j+1} = 1` for `j ≤ n` and
finitely generated `π_{i+2}` at `b₀`, `PCAt` holds on `π_{k+2}` for every `k ≤ n + g`. -/
theorem pcAt_tower (g : ℕ) : ∀ (n : ℕ) (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌),
    Subsingleton B.π₀ → (∀ j < n + 1, ∀ y : B _⦋0⦌, Subsingleton (KanCx.π B (j + 1) y)) →
    (∀ i, FGπ B b₀ i) → ∀ k ≤ n + g,
    letI := kanComplex_affineCompletion (Fp.{u} p) B b₀
    PCAt p B b₀ (k + 1) (mul_comm_π_kan B b₀ k) (mul_comm_π_kan _ _ k) := by
  induction g with
  | zero =>
    intro n B _ b₀ h0 hc hfg k hk
    let _ := kanComplex_affineCompletion (Fp.{u} p) B b₀
    rcases Nat.lt_or_ge k n with h | h
    · have hC := completion_conn p B b₀ (n + 1) h0 hc
      exact PCAt.of_subsingleton p _ _ _ _ _ (hc (k + 1) (by omega) b₀) (hC.2 (k + 1) (by omega) _)
    · obtain rfl : k = n := by omega
      exact pcAt_step_bottom p b₀ k h0 hc (hfg k)
  | succ g ih =>
    intro n B _ b₀ h0 hc hfg k hk
    let _ := kanComplex_affineCompletion (Fp.{u} p) B b₀
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rcases Nat.lt_or_ge k n with h' | h'
      · have hC := completion_conn p B b₀ (n + 1) h0 hc
        exact PCAt.of_subsingleton p _ _ _ _ _ (hc (k + 1) (by omega) b₀)
          (hC.2 (k + 1) (by omega) _)
      · obtain rfl : k = n := by omega
        exact pcAt_step_bottom p b₀ k h0 hc (hfg k)
    · let f := intKillMap B b₀ (n + 2)
      have hG := kG_conc' b₀ n h0 hc
      have _ := kG_fib b₀ n h0 hc
      have hf := bijective_mapπ_intKillMap B b₀ n h0 hc
      let e₀ := kpt n hG f b₀
      have hE0 := kE_connected n hG f b₀ h0
      have hEb : ∀ j < n + 2, Subsingleton (KanCx.π (KE f) (j + 1) e₀) := fun j hj =>
        subsingleton_π_kE n hG f b₀ (fun j hj => hc j hj b₀) hf j (by omega)
      have hEall : ∀ j < n + 1 + 1, ∀ x, Subsingleton (KanCx.π (KE f) (j + 1) x) := fun j hj x =>
        subsingleton_π_of_basepoint hE0 e₀ x j (hEb j hj)
      have hfgE : ∀ i, FGπ (KE f) e₀ i := by
        intro i
        rcases Nat.lt_or_ge i (n + 1) with hi | hi
        · exact FGπ.of_subsingleton e₀ i (hEb (i + 1) (by omega))
        · obtain ⟨t, rfl⟩ : ∃ t, i = t + n := ⟨i - n, by omega⟩
          refine FGπ.of_bij (kq f) e₀ (t + n) ?_ (hfg (t + n))
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          have := bijective_mapπ_kq n hG f b₀ t'
          rw [show t' + 1 + n + 1 + 1 = t' + n + 3 by omega]
          exact this
      have hKE := ih (n + 1) (KE f) e₀ hE0 hEall hfgE k (by omega)
      exact pcAt_step_up p b₀ n h0 hc (hfg n) k (by omega) hKE

/-- **The `𝔽_p`-completion of a simply connected Kan complex of finite type**: for a Kan complex
`B` with one component, trivial `π_1` at every vertex and finitely generated `π_{i+2}(B, b₀)`,
the completion unit induces `π_{k+2}(B, b₀) ⊗ ℤ_p ≅ π_{k+2}(B^∧_p, unit b₀)`, `a ⊗ 1 ↦ unit_* a`,
for every `k`. -/
theorem pcAt_simplyConnected (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌)
    (h0 : Subsingleton B.π₀) (h1 : ∀ y : B _⦋0⦌, Subsingleton (KanCx.π B 1 y))
    (hfg : ∀ i, FGπ B b₀ i) (k : ℕ) :
    letI := kanComplex_affineCompletion (Fp.{u} p) B b₀
    PCAt p B b₀ (k + 1) (mul_comm_π_kan B b₀ k) (mul_comm_π_kan _ _ k) :=
  pcAt_tower p k 0 B b₀ h0 (fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y) hfg k (by omega)

end Tower

end StableAdams.ArithmeticFractureSquare.ModP
