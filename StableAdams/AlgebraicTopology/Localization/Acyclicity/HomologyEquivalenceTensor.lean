module

public import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceFiber
import all TauCeti.Topology.Homotopy.GenLoop.Map
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tensoring the fibration sequence with `R`

Ingredients of `proof-simply-connected-r-homology-homotopy-comparison` (second paragraph).

* `bijective_lTensor_of_sTorsion`: a homomorphism of abelian groups whose kernel is `S`-torsion
  and whose cokernel is `S`-torsion becomes bijective after `R ⊗_ℤ -`, `R = S⁻¹ℤ`
  (exactness of `R ⊗ -`, `LocalizationCalculus.tensor_exact`, and
  `LocalizationCalculus.tensor_subsingleton_iff`).
* `sTorsion_ker` / `sTorsion_coker`: for the mapping-path fibration `F → M_f → Y` of `f` with
  `π_iF` elementwise `S`-torsion for all `i ≥ 1`, the map `π_nX → π_nY` (`n ≥ 2`) has
  `S`-torsion kernel and cokernel, by exactness of
  `π_nF → π_nM_f → π_nY → π_{n-1}F` (`Serre.mappingPath_homotopy_sequence`), `π_nX ≅ π_nM_f`
  through the constant-path section, and multiplicativity of the connecting map in degrees
  `n ≥ 2` (`Serre.fibBoundaryHom`). At `n = 2` the last fibre term is the abelian `π₁F`, whose
  `S`-torsion is the degree-one clause of `simple-r-acyclic-space-homotopy`.

This is the "tensor the long exact sequence with the flat module `R`" step of the proof record,
applied to the four-term pieces of the sequence (kernel and cokernel) rather than to the whole
sequence at once.
-/

open CategoryTheory TensorProduct
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison

/-! ### Algebra -/

/-- **`R ⊗ φ` is bijective when `ker φ` and `coker φ` are `S`-torsion.** The `ℤ`-module
structure on `R = S⁻¹ℤ` is arbitrary (all agree). -/
theorem bijective_lTensor_of_sTorsion (S : Submonoid ℤ)
    [inst : Module ℤ (LocalizationCalculus.R S)] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (φ : A →ₗ[ℤ] B) (hker : ∀ a : A, φ a = 0 → ∃ s ∈ S, s • a = 0)
    (hcoker : ∀ b : B, ∃ s ∈ S, s • b ∈ LinearMap.range φ) :
    Function.Bijective (φ.lTensor (LocalizationCalculus.R S)) := by
  obtain rfl : inst = (OreLocalization.instModuleOfIsScalarTower :
      Module ℤ (LocalizationCalculus.R S)) := Subsingleton.elim _ _
  constructor
  · have hex := LocalizationCalculus.tensor_exact S (LinearMap.exact_subtype_ker_map φ)
    have hK := (LocalizationCalculus.tensor_subsingleton_iff S (LinearMap.ker φ)).2 fun a => by
      obtain ⟨s, hs, h⟩ := hker a.1 a.2
      exact ⟨s, hs, Subtype.ext (by simpa using h)⟩
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (hex x).1 hx
    rw [@Subsingleton.elim _ hK y 0, map_zero]
  · intro z
    have hex := LocalizationCalculus.tensor_exact S (LinearMap.exact_map_mkQ_range φ)
    have hQ := (LocalizationCalculus.tensor_subsingleton_iff S (B ⧸ LinearMap.range φ)).2
      fun q => by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨s, hs, h⟩ := hcoker b
        refine ⟨s, hs, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact h
    exact (hex z).1 (@Subsingleton.elim _ hQ _ _)

/-! ### The two homotopy-group APIs agree -/

theorem map_eq_sffc01 {N : Type*} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) (a : HomotopyGroup N X x) :
    HomotopyGroup.map g hg a = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg a := by
  induction a using Quotient.inductionOn
  exact rfl

/-! ### Kernel and cokernel of `π_n f` -/

section Sequence

variable (S : Submonoid ℤ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X, Y)) (x₀ : X)

/-- The base point `(x₀, const_{f x₀})` of `M_f`. -/
abbrev q₀ : mappingPath f := (fibBase f (rfl : f x₀ = f x₀)).1

/-- `π_n` of the constant-path section `X → M_f`. -/
abbrev constHom (n : ℕ) : π_ n X x₀ → HomotopyGroup (Fin n) (mappingPath f) (q₀ f x₀) :=
  StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (y := q₀ f x₀) (mappingPathConst f) rfl

/-- `π_n` of the endpoint map after the constant section is `π_n f`. -/
theorem map_endpoint_const (n : ℕ) (a : π_ n X x₀) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (endpointMap f)
        (fiber_spec (fibBase f (rfl : f x₀ = f x₀))) (constHom f x₀ n a) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl a := by
  induction a using Quotient.inductionOn
  rfl

/-- The constant section is bijective on `π_n`. -/
theorem bijective_map_const (n : ℕ) : Function.Bijective (constHom f x₀ n) :=
  (isCubicalWeakEquivalence_mappingPathConst f).2.2 n x₀

theorem constHom_zpow (k : ℕ) (a : π_ (k + 2) X x₀) (s : ℤ) :
    constHom f x₀ (k + 2) (a ^ s) = constHom f x₀ (k + 2) a ^ s :=
  map_zpow (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (y := q₀ f x₀) (N := Fin (k + 2)) (mappingPathConst f)
    rfl) a s

/-- **The kernel of `π_nX → π_nY` (`n = k + 2`) is `S`-torsion** when `π_nF` is. -/
theorem sTorsion_ker (k : ℕ)
    (hF : ∀ w : Additive (π_ (k + 2) (fiber (endpointMap f) (f x₀)) (fibBase f rfl)),
      ∃ s ∈ S, s • w = 0)
    (a : Additive (π_ (k + 2) X x₀))
    (ha : MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) f rfl) a = 0) :
    ∃ s ∈ S, s • a = 0 := by
  have hseq := mappingPath_homotopy_sequence f (f x₀) (fibBase f rfl)
  have hm : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (endpointMap f)
      (fiber_spec (fibBase f (rfl : f x₀ = f x₀))) (constHom f x₀ (k + 2) (Additive.toMul a)) =
        ⟦GenLoop.const⟧ := by
    rw [map_endpoint_const, ← map_eq_sffc01]
    exact congrArg Additive.toMul ha
  have hm' : constHom f x₀ (k + 2) (Additive.toMul a) ∈ Set.range
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (fiberIncl (endpointMap f) (f x₀))
        (rfl : fiberIncl (endpointMap f) (f x₀) (fibBase f rfl) = (fibBase f rfl).1)) := by
    rw [hseq.1 (k + 2)]
    exact hm
  obtain ⟨w, hw⟩ := hm'
  obtain ⟨s, hs, hsw⟩ := hF (Additive.ofMul w)
  refine ⟨s, hs, ?_⟩
  have hsw' : w ^ s = 1 := congrArg Additive.toMul hsw
  have key : constHom f x₀ (k + 2) (Additive.toMul a ^ s) = constHom f x₀ (k + 2) 1 := by
    rw [constHom_zpow, ← hw]
    have h1 := map_zpow (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
      (fiberIncl (endpointMap f) (f x₀))
      (rfl : fiberIncl (endpointMap f) (f x₀) (fibBase f rfl) = (fibBase f rfl).1)) w s
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, hsw',
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_one] at h1
    exact h1.symm.trans (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_one _ _).symm
  exact congrArg Additive.ofMul ((bijective_map_const f x₀ (k + 2)).1 key)

/-- `S`-torsion of `π_{j+1}F` in multiplicative form, from the degree-one and higher clauses. -/
theorem sTorsion_mul_of_clauses {F : Type u} [TopologicalSpace F] {e : F}
    (hab : ∀ a b : π_ 1 F e, a * b = b * a)
    (h1 : ∀ a : PostnikovTower.PiOneAb F e hab, ∃ s ∈ S, s • a = 0)
    (h2 : ∀ (k : ℕ) (a : Additive (π_ (k + 2) F e)), ∃ s ∈ S, s • a = 0) (j : ℕ)
    (w : π_ (j + 1) F e) : ∃ s ∈ S, w ^ s = 1 := by
  rcases j with _ | k
  · obtain ⟨s, hs, h⟩ := h1 (Additive.ofMul w)
    exact ⟨s, hs, congrArg Additive.toMul h⟩
  · obtain ⟨s, hs, h⟩ := h2 k (Additive.ofMul w)
    exact ⟨s, hs, congrArg Additive.toMul h⟩

/-- **The cokernel of `π_nX → π_nY` (`n = k + 2`) is `S`-torsion** when `π_{n-1}F` is. -/
theorem sTorsion_coker (k : ℕ)
    (hF : ∀ w : π_ (k + 1) (fiber (endpointMap f) (f x₀)) (fibBase f rfl), ∃ s ∈ S, w ^ s = 1)
    (b : Additive (π_ (k + 2) Y (f x₀))) :
    ∃ s ∈ S, s • b ∈ LinearMap.range
      (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) f rfl)).toIntLinearMap := by
  have hseq := mappingPath_homotopy_sequence f (f x₀) (fibBase f rfl)
  let δ := fibBoundaryHom (isSerreFibration_endpointMap f) (fibBase f (rfl : f x₀ = f x₀)) k
  obtain ⟨s, hs, hδ⟩ := hF (δ (Additive.toMul b))
  refine ⟨s, hs, ?_⟩
  have hb : Additive.toMul b ^ s ∈ fibBoundary (isSerreFibration_endpointMap f) (fibBase f rfl)
      (k + 1) ⁻¹' {(⟦GenLoop.const⟧ : HomotopyGroup (Fin (k + 1)) _ (fibBase f rfl))} := by
    change δ (Additive.toMul b ^ s) = ⟦GenLoop.const⟧
    rw [map_zpow, hδ]
    rfl
  rw [← hseq.2.1 (k + 1)] at hb
  obtain ⟨m, hm⟩ := hb
  obtain ⟨a, rfl⟩ := (bijective_map_const f x₀ (k + 2)).2 m
  refine ⟨Additive.ofMul a, ?_⟩
  change Additive.ofMul (HomotopyGroup.map f rfl a) = s • b
  rw [map_eq_sffc01, ← map_endpoint_const]
  exact congrArg Additive.ofMul hm

end Sequence

end StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison
