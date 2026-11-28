module

public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercoverCech
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercover
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.HypercoverLeg
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.FiniteType
public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TotallySplit
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.RowHypercover
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ResolutionStageLinear
public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.H0Surjective
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.AugmentationKernelHomology
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArbitraryCoefficients
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.RhoKernel
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.StageInduction
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pro-finite-dimensional homology: the field-coefficient comparison suffices

`ProFinDim F n`: every `j` has a refinement `f : j' ⟶ j` along which the image of
`H_n(F j'; k) → H_n(F j; k)` is finite-dimensional. This is weaker than objectwise
finite-dimensionality, which fails for rigid hypercovers.

* **`hProCokerZero_of_proCohInj_proFinDim`**: classwise `ConstCoh.ProCohInj k α n` and
  `ProFinDim G n` give the uniform `HProCokerZero α n`.

Applications, with `ArtinComparisonHyp` (the field-coefficient comparison), finiteness of
`H_*(singX ptFunctor X; 𝔽_p)` and `ProFinDim` of `H_*(π₀ diag V; 𝔽_p)`:

* `rho_hPro_of_artin_finT_proFinDim`: the uniform pro-isomorphism of `ρ`;
* **`rhoGoal_of_artin_finT_proFinDim`**: the literal completed `ρ` goal;
* `compMid_hPro_of_rhoUniform_natIso`: the uniform pro-isomorphism of `compMid` from that of `ρ`
  and Proposition 8.2.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

section generic

open ConstCoh

variable {k : Type u} [Field k] {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{u}} (α : F ⟶ G)
  (n : ℕ)

variable (k) in
/-- **Pro-finite-dimensional homology.** -/
def ProFinDim (F : J ⥤ SSet.{u}) (n : ℕ) : Prop :=
  ∀ j : J, ∃ (j' : J) (f : j' ⟶ j), FiniteDimensional k (LinearMap.range (HHmap k (F.map f) n))

variable [Quiver.IsThin J] [IsCofiltered J]

set_option maxHeartbeats 2000000 in
/-- **The cokernel half from classwise injectivity and pro-finite-dimensionality of the
target.** -/
theorem hProCokerZero_of_proCohInj_proFinDim (hG : ProFinDim k G n) (h : ProCohInj k α n) :
    HProCokerZero (k := k) α n := by
  intro j
  obtain ⟨j₁, f₁, hW⟩ := hG j
  let W := LinearMap.range (HHmap k (G.map f₁) n)
  let R := LinearMap.range (HHmap k (α.app j) n)
  let W' : Submodule k (HH k (G.obj j) n ⧸ R) := W.map R.mkQ
  have : FiniteDimensional k W' := inferInstance
  let b := Module.finBasis k (Module.Dual k W')
  have hext := fun i => LinearMap.exists_extend (b i)
  choose φ hφ using hext
  let dd : ∀ i, ConstCoh.H k (G.obj j) n := fun i => (dualE (G.obj j) n).symm (φ i ∘ₗ R.mkQ)
  have hdd : ∀ i, ConstCoh.Hmap k (α.app j) n (dd i) = 0 := fun i => by
    apply (dualE (F.obj j) n).injective
    rw [LinearEquiv.map_zero]
    refine LinearMap.ext fun c => ?_
    rw [dualE_natural, LinearEquiv.apply_symm_apply, LinearMap.zero_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).2 ⟨c, rfl⟩, LinearMap.map_zero]
  have hc := fun i => h j (dd i) (hdd i)
  choose j' f hf using hc
  obtain ⟨j₂, f₂, hj₂⟩ := exists_common j₁ j'
  refine ⟨j₂, f₂ ≫ f₁, fun x => ?_⟩
  have hyW : HHmap k (G.map (f₂ ≫ f₁)) n x ∈ W :=
    ⟨HHmap k (G.map f₂) n x, by rw [G.map_comp, HHmap_comp_apply]⟩
  have hzW : R.mkQ (HHmap k (G.map (f₂ ≫ f₁)) n x) ∈ W' := ⟨_, hyW, rfl⟩
  let z : W' := ⟨_, hzW⟩
  have hb : ∀ i, b i z = 0 := fun i => by
    rw [← LinearMap.congr_fun (hφ i) z]
    change (φ i ∘ₗ R.mkQ) (HHmap k (G.map (f₂ ≫ f₁)) n x) = 0
    let g : j₂ ⟶ j' i := (hj₂ i).some
    have hfg : f₂ ≫ f₁ = g ≫ f i := Subsingleton.elim _ _
    rw [hfg, Functor.map_comp, HHmap_comp_apply]
    have h1 := dualE_natural (G.map (f i)) n (dd i) (HHmap k (G.map g) n x)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← h1, hf i, LinearEquiv.map_zero, LinearMap.zero_apply]
  have hev : Module.Dual.eval k W' z = 0 := b.ext fun i => by
    rw [Module.Dual.eval_apply, hb i]
    rfl
  have h0 : z = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k z).1 fun ψ => ?_
    have := LinearMap.congr_fun hev ψ
    rw [Module.Dual.eval_apply] at this
    exact this
  have h0' : R.mkQ (HHmap k (G.map (f₂ ≫ f₁)) n x) = 0 := congrArg Subtype.val h0
  rw [Submodule.mkQ_apply] at h0'
  obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero R).1 h0'
  exact ⟨c, hc⟩

end generic

section actual

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle Generality LiftOver SimplicialZigzag
 StableAdams.ArithmeticFractureSquare.Totalization HoLim ConstCoh

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
  (p : ℕ) [Fact p.Prime]

include hL in
/-- **The uniform pro-isomorphism of `ρ`** from `ArtinComparisonHyp`, finiteness of
`H_n(singX ptFunctor X)` and `ProFinDim` of `H_n(π₀ diag V)`. -/
theorem rho_hPro_of_artin_finT_proFinDim (n : ℕ)
    (hA : letI := isLocallyNoetherian_of_lft X hL; ArtinComparisonHyp (ZMod p) X n)
    (hT : FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor X) n))
    (hP : letI := isLocallyNoetherian_of_lft X hL;
      ProFinDim (ZMod p) (SimplicialRigidHypercover.hyperType ℂ (Xs X)) n) :
    letI := isLocallyNoetherian_of_lft X hL
    HProKerZero (k := ZMod p) (analyticρh ℂ X) n ∧ HProCokerZero (k := ZMod p) (analyticρh ℂ X) n := by
  let := isLocallyNoetherian_of_lft X hL
  have h := (proCohIso_analyticρh_iff (ZMod p) X n).2 hA
  exact ⟨hProKerZero_of_constTarget (analyticτh ℂ X) (analyticDescentWE X) _ n hT h.surj,
    hProCokerZero_of_proCohInj_proFinDim _ n hP h.inj⟩

include hL in
/-- **The literal completed `ρ` goal** from `ArtinComparisonHyp`, finiteness of
`H_*(singX ptFunctor X)` and `ProFinDim` of `H_*(π₀ diag V)`, in every degree. -/
theorem rhoGoal_of_artin_finT_proFinDim (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌))
    (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)
    (hA : letI := isLocallyNoetherian_of_lft X hL; ∀ n, ArtinComparisonHyp (ZMod p) X n)
    (hT : ∀ n, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor X) n))
    (hP : letI := isLocallyNoetherian_of_lft X hL;
      ∀ n, ProFinDim (ZMod p) (SimplicialRigidHypercover.hyperType ℂ (Xs X)) n) :
    letI := isLocallyNoetherian_of_lft X hL
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (analyticρh ℂ X) (completionFunctor₀ p))) := by
  let := isLocallyNoetherian_of_lft X hL
  exact rhoGoal_of_stageProIso X hL p x₀ hx₀ (kStage_proIso_of_zero (k := ZMod p)
    (shBaseCoh X x₀ hx₀) (rhoCoh X x₀ hx₀) (analyticρh ℂ X) (fun _ => rfl) fun n =>
      have h := rho_hPro_of_artin_finT_proFinDim X hL p n (hA n) (hT n) (hP n)
      ⟨proKerZero_kStage_zero _ n h.1, proCokerZero_kStage_zero _ n h.2⟩)

include hL in
/-- The uniform pro-isomorphism of `compMid` from that of `ρ` and Proposition 8.2. -/
theorem compMid_hPro_of_rhoUniform_natIso (n : ℕ)
    (hρ : letI := isLocallyNoetherian_of_lft X hL;
      HProKerZero (k := ZMod p) (analyticρh ℂ X) n ∧ HProCokerZero (k := ZMod p) (analyticρh ℂ X) n)
    (hτ : letI := isLocallyNoetherian_of_lft X hL; IsIso (Pro.natMap (SimplicialZigzag.τPro ℂ (Xs X)))) :
    letI := isLocallyNoetherian_of_lft X hL
    HProKerZero (k := ZMod p) (compMid X) n ∧ HProCokerZero (k := ZMod p) (compMid X) n := by
  let := isLocallyNoetherian_of_lft X hL
  have hτ' := hProCohAll_of_isIso_natMap (k := ZMod p) (SimplicialZigzag.τ ℂ (Xs X)) hτ n
  have hτu : HProKerZero (k := ZMod p) (SimplicialZigzag.τ ℂ (Xs X)) n ∧
      HProCokerZero (k := ZMod p) (SimplicialZigzag.τ ℂ (Xs X)) n :=
    ⟨hProKerZero_of_all _ n hτ'.1, hProCokerZero_of_all _ n hτ'.2⟩
  have hc := hPro_comp _ _ n hρ hτu
  rw [← μS_comp X] at hc
  exact hPro_cancel_left (μS X) (compMid X) n
    (fun V => HHmap_bijective_of_weq _ (isWeak_μS_app X V) n) hc

variable (hC : ∀ q : ℕ, CompactSpace ((Xs X).obj (op ⦋q⦌)))
  (hA : ∀ (q : ℕ) (s : Finset ((Xs X).obj (op ⦋q⦌))),
    ∃ U : ((Xs X).obj (op ⦋q⦌)).Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U)
  [Nonempty (X.obj (op ⦋0⦌)).left]

end actual

end HolimTot

end StableAdams.EtaleHomotopyType
