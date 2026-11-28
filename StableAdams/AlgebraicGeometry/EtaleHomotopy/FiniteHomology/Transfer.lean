module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.FiniteHomology.ProFiniteDimensional
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.ConstantDiagram
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ReductionToRho
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArbitraryCoefficients
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transfer of pro-finite-dimensional homology

`ProFinDim k F n` is not an objectwise statement; it is transported here along the
actual comparison maps.

* **`proFinDim_of_hProKerZero`**: for a strict map `α : F ⟶ G`, `ProFinDim G n` and the uniform
  kernel condition `HProKerZero α n` give `ProFinDim F n`. The composite
  `H_n(F j₂) → H_n(F j₁) → H_n(F j)` factors through the finite-dimensional image of
  `H_n(G f₂) ∘ H_n(α_{j₂})`, since its kernel contains that of `H_n(α_{j₁}) ∘ H_n(F f₂)`.
* **`proFinDim_restrict`**: restriction along `Φ : I ⥤ I'` (thin target) such that every
  `i' ⟶ Φ i` is refined by some `Φ i'' ⟶ i'` with `i'' ⟶ i`.
* Actual: **`proFinDim_hyperType_of_cech`**: for quasi-compact AF terms, `ProFinDim` of the rigid
  Čech side `G₀ ⋙ retS` gives `ProFinDim` of `hyperType`, through the strict map `τ` and
  Proposition 8.2 (`isIso_natMap_τPro_AF`, `hProCohAll_of_isIso_natMap`).
  **`proFinDim_G₀_retS_of_PS`**: `ProFinDim` of `retS` on the poset of simplicial rigid covers gives
  it for `G₀ ⋙ retS` on `I_X`, through `R₀` and the counit `G₀_counit`.
-/

noncomputable section

universe u v₁ u₁ v₂ u₂

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

section generic

variable {k : Type u} [Field k] {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{u}} (α : F ⟶ G)
  (n : ℕ)

lemma finiteDimensional_range_of_ker_le {V W W' : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] (A : V →ₗ[k] W) (B : V →ₗ[k] W')
    (hA : FiniteDimensional k (LinearMap.range A)) (hle : LinearMap.ker A ≤ LinearMap.ker B) :
    FiniteDimensional k (LinearMap.range B) := by
  have : FiniteDimensional k (V ⧸ LinearMap.ker A) :=
    LinearEquiv.finiteDimensional A.quotKerEquivRange.symm
  rw [← Submodule.range_liftQ (LinearMap.ker A) B hle]
  exact LinearMap.finiteDimensional_range _

/-- **`ProFinDim` of the target and the uniform kernel condition give `ProFinDim` of the source.** -/
theorem proFinDim_of_hProKerZero (hG : ProFinDim k G n) (hk : HProKerZero (k := k) α n) :
    ProFinDim k F n := by
  intro j
  obtain ⟨j₁, f₁, h₁⟩ := hk j
  obtain ⟨j₂, f₂, h₂⟩ := hG j₁
  refine ⟨j₂, f₂ ≫ f₁, ?_⟩
  have hA : FiniteDimensional k (LinearMap.range (HHmap k (G.map f₂) n ∘ₗ HHmap k (α.app j₂) n)) :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  refine finiteDimensional_range_of_ker_le _ _ hA fun x hx => ?_
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← HHmap_naturality] at hx
  rw [LinearMap.mem_ker, Functor.map_comp, HHmap_comp_apply]
  exact h₁ _ hx

/-- **`ProFinDim` restricts along initial-type functors.** -/
theorem proFinDim_restrict {I : Type u₂} [Category.{v₂} I] {I' : Type u₁} [Category.{v₁} I']
    [Quiver.IsThin I'] (Φ : I ⥤ I') (F : I' ⥤ SSet.{u})
    (hΦ : ∀ (i : I) (i' : I') (_ : i' ⟶ Φ.obj i), ∃ (i'' : I) (_ : i'' ⟶ i), Nonempty (Φ.obj i'' ⟶ i'))
    (hF : ProFinDim k F n) : ProFinDim k (Φ ⋙ F) n := by
  intro i
  obtain ⟨i', f', h'⟩ := hF (Φ.obj i)
  obtain ⟨i'', g, ⟨e⟩⟩ := hΦ i i' f'
  refine ⟨i'', g, ?_⟩
  have hfg : Φ.map g = e ≫ f' := Subsingleton.elim _ _
  change FiniteDimensional k (LinearMap.range (HHmap k (F.map (Φ.map g)) n))
  rw [hfg, Functor.map_comp]
  have hle : LinearMap.range (HHmap k (F.map e ≫ F.map f') n) ≤ LinearMap.range (HHmap k (F.map f') n) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨HHmap k (F.map e) n x, (HHmap_comp_apply _ _ n x).symm⟩
  exact Submodule.finiteDimensional_of_le hle

end generic

section actual

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle Generality LiftOver SimplicialZigzag
  StableAdams.ArithmeticFractureSquare.Totalization HoLim ConstCoh

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
  (hC : ∀ q : ℕ, CompactSpace ((Xs X).obj (op ⦋q⦌)))
  (hA : ∀ (q : ℕ) (s : Finset ((Xs X).obj (op ⦋q⦌))),
    ∃ U : ((Xs X).obj (op ⦋q⦌)).Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U)
  (p : ℕ) [Fact p.Prime]

include hL hC hA in
/-- **`ProFinDim` of `hyperType` from `ProFinDim` of the rigid Čech side**, quasi-compact AF
terms. -/
theorem proFinDim_hyperType_of_cech (n : ℕ)
    (hc : letI := isLocallyNoetherian_of_lft X hL;
      ProFinDim (ZMod p) (G₀ ℂ (Xs X) ⋙ retS ℂ (Xs X)) n) :
    letI := isLocallyNoetherian_of_lft X hL
    ProFinDim (ZMod p) (SimplicialRigidHypercover.hyperType ℂ (Xs X)) n := by
  let := isLocallyNoetherian_of_lft X hL
  have hτ := hProCohAll_of_isIso_natMap (k := ZMod p) (SimplicialZigzag.τ ℂ (Xs X))
    (isIso_natMap_τPro_AF X hL hC hA) n
  exact proFinDim_of_hProKerZero _ n hc (hProKerZero_of_all _ n hτ.1)

include hL in
/-- **`ProFinDim` of `G₀ ⋙ retS` on `I_X` from `ProFinDim` of `retS` on the poset of simplicial
rigid covers.** -/
theorem proFinDim_G₀_retS_of_PS (n : ℕ)
    (hc : letI := isLocallyNoetherian_of_lft X hL; ProFinDim (ZMod p) (retS ℂ (Xs X)) n) :
    letI := isLocallyNoetherian_of_lft X hL
    ProFinDim (ZMod p) (G₀ ℂ (Xs X) ⋙ retS ℂ (Xs X)) n := by
  let := isLocallyNoetherian_of_lft X hL
  refine proFinDim_restrict n (G₀ ℂ (Xs X)) (retS ℂ (Xs X)) (fun V T _ => ?_) hc
  obtain ⟨V'', g₁, g₂⟩ : ∃ (V'' : SimplicialRigidHypercover ℂ (Xs X)) (_ : V'' ⟶ V),
      Nonempty (V'' ⟶ (R₀ ℂ (Xs X)).obj T) := by
    let c := IsCofiltered.min V ((R₀ ℂ (Xs X)).obj T)
    exact ⟨c, IsCofiltered.minToLeft _ _, ⟨IsCofiltered.minToRight _ _⟩⟩
  obtain ⟨g₂⟩ := g₂
  exact ⟨V'', g₁, ⟨(G₀ ℂ (Xs X)).map g₂ ≫ (G₀_counit ℂ (Xs X)).app T⟩⟩

end actual

end HolimTot

end StableAdams.EtaleHomotopyType
