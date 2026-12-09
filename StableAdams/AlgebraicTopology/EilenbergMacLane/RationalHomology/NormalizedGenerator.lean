module



public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import StableAdams.Topology.Sphere.Defs
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Module.Injective
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient

/-!
# A normalized rational generator of the first homotopy group of a highly connected space

Let `g : X → Y` with `Y` path connected, `π_i(Y) = 0` for `1 ≤ i < k` (`k ≥ 2`), `π_k(X, x₀) ≅ ℤ` and
`g_*` bijective on `π_k`.  Then there are a map `s : S^k → X`, a class `c ∈ H_k(S^k; ℚ)` and a class
`ι ∈ H^k(Y; ℚ)` with `⟨(g ∘ s)^* ι, c⟩ = 1` (`StableAdams.OddSphereHomotopyType.Rational.exists_normalized_generator`).

## Proof

* `s` is the sphere map `GenLoop.toSphere p` of a generalized loop `p` representing a generator of
  `π_k(X, x₀)`, and `c` is the rational singular class of the canonical cube `cubeToSphere k` of the
  sphere (transported by the cubical–simplicial comparison).
* By naturality of the cubical Hurewicz class, `(g ∘ s)_* c` is the rational cubical Hurewicz class of
  `g ∘ p`.  It is nonzero: if it bounded, clearing denominators (`exists_int_boundary`) would make a
  positive multiple of the integral cubical Hurewicz class of `g ∘ p` bound, but the integral cubical
  Hurewicz map of the `(k - 1)`-connected space `Y` is injective and `π_k(Y, g x₀) ≅ ℤ` is torsion free.
* Over the field `ℚ` there is a linear form taking the value `1` on the nonzero vector `(g ∘ s)_* c`,
  and the Kronecker map `H^k(Y; ℚ) ≃ Hom(H_k(Y; ℚ), ℚ)` is an equivalence since `ℚ` is an injective
  `ℚ`-module (`baer_rat`).  Naturality of the Kronecker pairing gives `⟨(g ∘ s)^* ι, c⟩ = 1`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Topology Topology.Homotopy

namespace StableAdams.OddSphereHomotopyType.Rational

namespace RationalChainDenominators

open TauCeti

/-- Baer's criterion for `ℚ` over itself: the only ideals of the field `ℚ` are `⊥` and `⊤`. -/
theorem baer_rat : Module.Baer ℚ ℚ := by
  intro I g
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · exact ⟨0, fun x hx => by
      have : x = 0 := (Submodule.mem_bot ℚ).1 hx
      subst this
      rw [show (⟨0, hx⟩ : (⊥ : Ideal ℚ)) = 0 from rfl, map_zero, map_zero]⟩
  · refine ⟨LinearMap.toSpanSingleton ℚ ℚ (g ⟨1, Submodule.mem_top⟩), fun x hx => ?_⟩
    have : (⟨x, hx⟩ : (⊤ : Ideal ℚ)) = x • ⟨1, Submodule.mem_top⟩ := by ext; simp
    rw [this, map_smul]
    simp

instance : Module.Injective ℚ ℚ := baer_rat.injective

instance : CategoryTheory.Injective (ModuleCat.of ℚ ℚ) :=
  Module.injective_object_of_injective_module ℚ ℚ

variable {Y : Type} [TopologicalSpace Y]

/-- Change of coefficients `ℤ → ℚ` on unnormalized cubical chains. -/
noncomputable def castChain (n : ℕ) : CubicalChain Y ℤ n →+ CubicalChain Y ℚ n :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

@[simp]
lemma castChain_apply {n : ℕ} (f : CubicalChain Y ℤ n) (c : SingularCube Y n) :
    castChain n f c = (f c : ℚ) := rfl

lemma castChain_single {n : ℕ} (c : SingularCube Y n) (a : ℤ) :
    castChain n (Finsupp.single c a) = Finsupp.single c (a : ℚ) := by
  classical
  ext c'
  rw [castChain_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- Change of coefficients commutes with the cubical boundary. -/
lemma castChain_boundary {n : ℕ} (f : CubicalChain Y ℤ (n + 1)) :
    castChain n (CubicalChain.boundary Y ℤ ℤ n f) = CubicalChain.boundary Y ℚ ℚ n (castChain (n + 1) f) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single c a =>
    rw [castChain_single, CubicalChain.boundary_single, CubicalChain.boundary_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext c'
    simp only [castChain_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs <;> push_cast <;> ring

/-- **Clearing denominators.**  If the rational boundary of `b` is the cube `p` modulo degenerate
chains, then some positive multiple `N • p` is an integral boundary modulo degenerate chains. -/
theorem exists_int_boundary {n : ℕ} (p : SingularCube Y (n + 1)) (b : CubicalChain Y ℚ (n + 2))
    (hb : CubicalChain.boundary Y ℚ ℚ (n + 1) b - Finsupp.single p 1 ∈ CubicalChain.degenerate Y ℚ (n + 1)) :
    ∃ (N : ℕ) (b' : CubicalChain Y ℤ (n + 2)), 0 < N ∧
      CubicalChain.boundary Y ℤ ℤ (n + 1) b' - Finsupp.single p (N : ℤ) ∈
        CubicalChain.degenerate Y ℤ (n + 1) := by
  classical
  set N : ℕ := ∏ c ∈ b.support, (b c).den with hN
  have hNpos : 0 < N := Finset.prod_pos fun c _ => (b c).den_pos
  have hdvd : ∀ c, (b c).den ∣ N := by
    intro c
    by_cases hc : c ∈ b.support
    · exact Finset.dvd_prod_of_mem _ hc
    · rw [Finsupp.notMem_support_iff.1 hc]; simp
  let b' : CubicalChain Y ℤ (n + 2) :=
    Finsupp.mapRange (fun q : ℚ => q.num * ((N / q.den : ℕ) : ℤ)) (by simp) b
  have hb' : castChain (n + 2) b' = (N : ℚ) • b := by
    ext c
    simp only [castChain_apply, b', Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
    obtain ⟨d, hd⟩ := hdvd c
    have hq : N / (b c).den = d := by rw [hd, Nat.mul_div_cancel_left _ (b c).den_pos]
    rw [hq, hd]
    push_cast
    linear_combination (-(d : ℚ)) * Rat.mul_den_eq_num (b c)
  refine ⟨N, b', hNpos, ?_⟩
  rw [CubicalChain.mem_degenerate_iff] at hb ⊢
  intro c hc
  have h1 := congrArg (fun f => f c) (castChain_boundary (n := n + 1) b')
  simp only [castChain_apply] at h1
  rw [hb', map_smul] at h1
  have h2 := hb c hc
  simp only [Finsupp.sub_apply] at h2 ⊢
  have h3 : (((CubicalChain.boundary Y ℤ ℤ (n + 1) b' c - Finsupp.single p (N : ℤ) c : ℤ)) : ℚ) =
      (N : ℚ) * (CubicalChain.boundary Y ℚ ℚ (n + 1) b c - Finsupp.single p (1 : ℚ) c) := by
    push_cast
    rw [h1, Finsupp.smul_apply, smul_eq_mul, mul_sub]
    congr 1
    by_cases hpc : p = c
    · subst hpc; simp
    · simp [hpc]
  rw [h2, mul_zero] at h3
  exact_mod_cast h3

/-- **Rational vanishing forces integral torsion.**  If the rational cubical Hurewicz class of a
generalized loop vanishes, then a positive multiple of its integral cubical Hurewicz class vanishes. -/
theorem exists_nsmul_cubicalHurewicz_int_eq_zero {y : Y} {n : ℕ} (p : Ω^ (Fin (n + 1)) Y y)
    (h : GenLoop.cubicalHurewicz ℚ p = 0) :
    ∃ N : ℕ, 0 < N ∧ (N : ℤ) • GenLoop.cubicalHurewicz ℤ p = 0 := by
  classical
  let Kq := (normalizedCubicalChainComplex ℚ).obj (TopCat.of Y)
  let Kz := (normalizedCubicalChainComplex ℤ).obj (TopCat.of Y)
  let zq : Kq.cycles (n + 1) := Kq.moduleCatCyclesMk
    (NormalizedCubicalChain.ofCube Y ℚ (p : SingularCube Y (n + 1))) n (by simp)
    (by rw [normalizedCubicalChainComplex_obj_d_apply]; exact GenLoop.boundary_ofCube_eq_zero ℚ p)
  have hzq : Kq.homologyπ (n + 1) zq = 0 := by
    rw [GenLoop.homologyπ_eq_cubicalHurewicz ℚ p (Kq.iCycles_moduleCatCyclesMk _ _ _ _ _)]
    exact h
  obtain ⟨b, hb⟩ := (Kq.moduleCat_homologyπ_eq_zero_iff (m := n + 2) (by simp) zq).1 hzq
  have hbd : NormalizedCubicalChain.boundary Y ℚ (n + 1) b =
      NormalizedCubicalChain.ofCube Y ℚ (p : SingularCube Y (n + 1)) := by
    have e3 : Kq.iCycles (n + 1) (Kq.toCycles (n + 2) (n + 1) b) =
        NormalizedCubicalChain.ofCube Y ℚ (p : SingularCube Y (n + 1)) := by
      rw [hb]; exact Kq.iCycles_moduleCatCyclesMk _ _ _ _ _
    exact ((normalizedCubicalChainComplex_obj_d_apply (TopCat.of Y) (n + 1) b).symm.trans
      (ConcreteCategory.congr_hom (HomologicalComplex.toCycles_i Kq (n + 2) (n + 1)) b).symm).trans e3
  obtain ⟨bt, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [NormalizedCubicalChain.boundary_mk, NormalizedCubicalChain.ofCube_def,
    Submodule.Quotient.eq] at hbd
  obtain ⟨N, b', hN, hb'⟩ := exists_int_boundary (p : SingularCube Y (n + 1)) bt hbd
  refine ⟨N, hN, ?_⟩
  let zz : Kz.cycles (n + 1) := Kz.moduleCatCyclesMk
    (NormalizedCubicalChain.ofCube Y ℤ (p : SingularCube Y (n + 1))) n (by simp)
    (by rw [normalizedCubicalChainComplex_obj_d_apply]; exact GenLoop.boundary_ofCube_eq_zero ℤ p)
  have hzz : ConcreteCategory.hom (Kz.iCycles (n + 1)) zz =
      NormalizedCubicalChain.ofCube Y ℤ (p : SingularCube Y (n + 1)) :=
    Kz.iCycles_moduleCatCyclesMk _ _ _ _ _
  rw [← GenLoop.homologyπ_eq_cubicalHurewicz ℤ p hzz, ← map_zsmul]
  refine (Kz.moduleCat_homologyπ_eq_zero_iff (m := n + 2) (by simp) _).2
    ⟨(Submodule.Quotient.mk b' : NormalizedCubicalChain Y ℤ (n + 2)), ?_⟩
  apply Kz.moduleCat_iCycles_injective
  have e4 : NormalizedCubicalChain.boundary Y ℤ (n + 1)
      (Submodule.Quotient.mk b' : NormalizedCubicalChain Y ℤ (n + 2)) =
        (N : ℤ) • NormalizedCubicalChain.ofCube Y ℤ (p : SingularCube Y (n + 1)) := by
    rw [NormalizedCubicalChain.boundary_mk, NormalizedCubicalChain.ofCube_def,
      ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.eq _).2 hb'
  have e5 : ConcreteCategory.hom (Kz.iCycles (n + 1)) ((N : ℤ) • zz) =
      (N : ℤ) • NormalizedCubicalChain.ofCube Y ℤ (p : SingularCube Y (n + 1)) :=
    (map_zsmul _ _ _).trans (congrArg _ hzz)
  exact (((ConcreteCategory.congr_hom (HomologicalComplex.toCycles_i Kz (n + 2) (n + 1)) _).trans
    (normalizedCubicalChainComplex_obj_d_apply (TopCat.of Y) (n + 1) _)).trans e4).trans e5.symm

end RationalChainDenominators

open RationalChainDenominators TauCeti in
/-- **A normalized rational generator.**  Let `g : X → Y` be a map into a path connected space `Y`
with `π_i(Y) = 0` for `1 ≤ i < k` (`k ≥ 2`), such that `π_k(X, x₀) ≅ ℤ` and
`g_* : π_k(X, x₀) → π_k(Y, g x₀)` is bijective.  Then there are a map `s : S^k → X`, a class
`c ∈ H_k(S^k; ℚ)` and a class `ι ∈ H^k(Y; ℚ)` whose Kronecker pairing `⟨(g ∘ s)^* ι, c⟩` is `1`. -/
theorem exists_normalized_generator
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (g : C(X, Y)) (k : ℕ) [NeZero k] (hk : 2 ≤ k) (x₀ : X)
    (hY : ∀ i, 1 ≤ i → i < k → ∀ y : Y, Subsingleton (HomotopyGroup.Pi i Y y))
    (hπ : Nonempty (HomotopyGroup.Pi k X x₀ ≃* Multiplicative ℤ))
    (hg : Function.Bijective (HomotopyGroup.map (N := Fin k) g (rfl : g x₀ = g x₀))) :
    ∃ (s : C(StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k, X))
      (c : StableAdams.OddSphereHomotopyType.Rational.EM.HQ (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k) k)
      (ι : (TopCat.of Y).singularCohomology
        (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) k),
      (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k)).singularKronecker ℚ k
        (TopCat.singularCohomologyMap (TopCat.ofHom (g.comp s)) k ι) c = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨e⟩ := hπ
  -- a generalized loop `p` representing the generator `γ` of `π_k(X, x₀)`
  set γ : HomotopyGroup.Pi (n + 2) X x₀ := e.symm (Multiplicative.ofAdd 1) with hγ
  obtain ⟨p, hp⟩ : ∃ p : Ω^ (Fin (n + 2)) X x₀, (⟦p⟧ : HomotopyGroup (Fin (n + 2)) X x₀) = γ :=
    Quotient.exists_rep γ
  -- the sphere map `s` of `p` and the canonical cube `q` of the sphere
  let s : C(StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 2), X) := GenLoop.toSphere p
  let q : Ω^ (Fin (n + 2)) (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 2)) (sphereNorthPole (n + 2)) :=
    ⟨cubeToSphere (n + 2), fun y hy => cubeToSphere_eq_sphereNorthPole_iff.2 hy⟩
  have hs0 : (g.comp s) (sphereNorthPole (n + 2)) = g x₀ := by
    simp [s, GenLoop.toSphere_sphereNorthPole]
  have hmapq : GenLoop.map (g.comp s) hs0 q = GenLoop.map g rfl p := by
    ext z
    rw [GenLoop.map_apply, GenLoop.map_apply]
    exact congrArg g (GenLoop.toSphere_cubeToSphere p z)
  -- the rational class `c` of the sphere and its push-forward
  let c : ((singularChains ℚ).obj (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 2)))).homology (n + 2) :=
    (singularCubicalHomologyIso ℚ (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 2))) (n + 2)).inv
      (GenLoop.cubicalHurewicz ℚ q)
  have hpush : HomologicalComplex.homologyMap ((singularChains ℚ).map (TopCat.ofHom (g.comp s))) (n + 2) c =
      (singularCubicalHomologyIso ℚ (TopCat.of Y) (n + 2)).inv
        (GenLoop.cubicalHurewicz ℚ (GenLoop.map g rfl p)) := by
    have h := HomotopyGroup.singularCubicalHomologyIso_inv_cubicalHurewiczHom_naturality ℚ (n := n + 1)
      (g.comp s) hs0
      (Additive.ofMul (⟦q⟧ : HomotopyGroup (Fin (n + 1 + 1)) _ (sphereNorthPole (n + 2))))
    rw [HomotopyGroup.cubicalHurewiczHom_apply, HomotopyGroup.cubicalHurewiczHom_apply] at h
    erw [toMul_ofMul, toMul_ofMul, HomotopyGroup.map_mk, HomotopyGroup.cubicalHurewicz_mk,
      HomotopyGroup.cubicalHurewicz_mk, hmapq] at h
    exact h
  -- `Y` is `(k - 1)`-connected at `g x₀`
  have hY' : ∀ j < n + 2, Subsingleton (HomotopyGroup (Fin j) Y (g x₀)) := by
    intro j hj
    rcases j with _ | j
    · exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    · exact hY (j + 1) (by omega) (by omega) (g x₀)
  -- the rational Hurewicz class of `g ∘ p` is nonzero
  have hne : GenLoop.cubicalHurewicz ℚ (GenLoop.map g rfl p) ≠ 0 := by
    intro h0
    obtain ⟨N, hN, hNz⟩ := exists_nsmul_cubicalHurewicz_int_eq_zero _ h0
    have h1 : HomotopyGroup.cubicalHurewiczAddEquiv hY'
        ((N : ℤ) • Additive.ofMul (HomotopyGroup.map g rfl γ)) = 0 := by
      rw [map_zsmul, HomotopyGroup.cubicalHurewiczAddEquiv_apply, HomotopyGroup.cubicalHurewiczHom_apply,
        toMul_ofMul, ← hp, HomotopyGroup.map_mk, HomotopyGroup.cubicalHurewicz_mk]
      exact hNz
    have h2 := (HomotopyGroup.cubicalHurewiczAddEquiv hY').injective (h1.trans (map_zero _).symm)
    have h3 : HomotopyGroup.map g rfl (γ ^ (N : ℤ)) = HomotopyGroup.map g rfl 1 := by
      have h4 := congrArg Additive.toMul h2
      rw [toMul_zsmul, toMul_ofMul, toMul_zero] at h4
      rw [← HomotopyGroup.mapHom_apply (N := Fin (n + 2)), map_zpow, HomotopyGroup.mapHom_apply, h4,
        ← HomotopyGroup.mapHom_apply (N := Fin (n + 2)), map_one]
    have h5 : e (γ ^ (N : ℤ)) = e 1 := congrArg e (hg.1 h3)
    rw [map_zpow, e.map_one, hγ, MulEquiv.apply_symm_apply] at h5
    have h6 := congrArg Multiplicative.toAdd h5
    rw [toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul, mul_one] at h6
    omega
  -- the push-forward is a nonzero vector of `H_k(Y; ℚ)`
  have hv : HomologicalComplex.homologyMap ((singularChains ℚ).map (TopCat.ofHom (g.comp s))) (n + 2) c ≠ 0 := by
    rw [hpush]
    intro h
    apply hne
    have := congrArg (singularCubicalHomologyIso ℚ (TopCat.of Y) (n + 2)).hom h
    rwa [Iso.inv_hom_id_apply, map_zero] at this
  -- a linear form with value one on `v`, and the dual cohomology class
  set v := HomologicalComplex.homologyMap ((singularChains ℚ).map (TopCat.ofHom (g.comp s))) (n + 2) c
    with hvdef
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℚ (((singularChains ℚ).obj (TopCat.of Y)).homology (n + 2)), ψ v = 1 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (((singularChains ℚ).obj (TopCat.of Y)).homology (n + 2)), φ v ≠ 0 := by
      by_contra hcon
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℚ v).1 fun φ => not_not.1 fun h => hcon ⟨φ, h⟩)
    exact ⟨(φ v)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩
  have : Injective (𝟙_ (ModuleCat.{0} ℚ)) := inferInstanceAs (Injective (ModuleCat.of ℚ ℚ))
  let Φ : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℚ))).obj
      (TopCat.of Y) ⟶ 𝟙_ (ModuleCat.{0} ℚ) := ModuleCat.ofHom ψ
  let ι : (TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) (n + 2) :=
    ((TopCat.of Y).singularKroneckerEquiv ℚ (n + 2)).symm Φ
  refine ⟨s, c, ι, ?_⟩
  rw [TopCat.singularKronecker_naturality]
  have hι : (TopCat.of Y).singularKronecker ℚ (n + 2) ι = Φ := by
    rw [← TopCat.singularKroneckerEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [hι]
  exact hψ

end StableAdams.OddSphereHomotopyType.Rational
