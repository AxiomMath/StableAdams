module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.Torsor
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.OneSimplexSubdivision
public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.CochainToProCohomology
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.ProCohomology
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.SingularComplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The torsor of a singular 1-class kills it

* `torsProj_pullback_eval`: for a singular `1`-cocycle `φ` with local primitives on a locally
  path-connected space `T`, every singular `1`-simplex `σ` of the torsor satisfies
  `φ(π σ) = (σ 1).2 - (σ 0).2`. The proof covers `[0, 1]` by preimages of sheets, takes a Lebesgue
  number, subdivides (`sum_restr`) and telescopes.
* `torsProj_kills`: the class of `φ` pulls back to `0` along the torsor projection.
* `isPrim_of_vanishing`: a singular `1`-cocycle has a primitive on every subset `N` with
  `H¹(Sing N; k) = 0`.
* **`exists_covering_killing`**: on a locally path-connected space where every point has a
  neighbourhood with vanishing `H¹`, every class `c ∈ H¹(Sing T; k)` is killed by a surjective
  covering map whose fibres are in bijection with `k`.
-/

noncomputable section

open CategoryTheory Simplicial TopCat Opposite Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

open SheafCech ConstCoh Realization

variable {k : Type} [Field k] {T : TopCat.{0}} [LocallyPathConnectedSpace T]
  (φ : (toSSet.obj T) _⦋1⦌ → k)
  (hprim : ∀ x : T, ∃ (U : Set T) (h : T → k), IsOpen U ∧ x ∈ U ∧ IsPrim φ U h)

/-- The torsor as a topological space. -/
abbrev torsTop : TopCat.{0} := TopCat.of (Tors φ)

/-- The torsor projection as a morphism. -/
def torsHom : torsTop φ ⟶ T := TopCat.ofHom ⟨torsProj φ, continuous_torsProj φ hprim⟩

lemma ptI_zero : ptI 0 = stdSimplex.vertex 0 := by
  rw [ptI_of_mem le_rfl zero_le_one]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [pt1]

lemma ptI_one : ptI 1 = stdSimplex.vertex 1 := by
  rw [ptI_of_mem zero_le_one le_rfl]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [pt1]

lemma par_mem (z : stdSimplex ℝ (Fin 2)) : 0 ≤ par z ∧ par z ≤ 1 :=
  ⟨z.2.1 1, by linarith [z.2.1 0, sum_two z]⟩

include hprim in
/-- **The pulled-back cocycle is the coboundary of the second coordinate.** -/
theorem torsProj_pullback_eval (hφ : simpD k (toSSet.obj T) 1 φ = 0)
    (σ : (toSSet.obj (torsTop φ)) _⦋1⦌) :
    φ ((toSSet.map (torsHom φ hprim)).app _ σ) =
      (sing σ (Convexity.StdSimplex.single 1)).2 - (sing σ (Convexity.StdSimplex.single 0)).2 := by
  let σT := (toSSet.map (torsHom φ hprim)).app _ σ
  let g : ℝ → Tors φ := fun t => (torsTop φ).toSSetObjEquivSet _ σ (ptI t)
  have hg : Continuous g := ((torsTop φ).toSSetObjEquivSet _ σ).continuous.comp continuous_ptI
  have hsT : ∀ z, T.toSSetObjEquivSet _ σT z = ((torsTop φ).toSSetObjEquivSet _ σ z).1 :=
    fun z => rfl
  -- cover of [0, 1] by preimages of sheets
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ S : {S : Set (Tors φ) // S ∈ sheets φ}, g ⁻¹' S.1 := by
    intro t _
    obtain ⟨U, h, hU, hxU, hp⟩ := hprim (g t).1
    refine Set.mem_iUnion.2 ⟨⟨sheet U h ((g t).2 - h (g t).1), U, h, _, hU, hp, rfl⟩, ?_⟩
    exact ⟨hxU, by ring⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun S => (TopologicalSpace.isOpen_generateFrom_of_mem S.2).preimage hg) hcov
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hn0 : 0 < n + 1 := Nat.succ_pos n
  have hnR : (0 : ℝ) < n + 1 := by positivity
  rw [sum_restr k φ hφ σT (n + 1) hn0]
  have hpiece : ∀ i ∈ Finset.range (n + 1),
      φ (restr σT (i / (n + 1 : ℕ)) ((i + 1) / (n + 1 : ℕ))) =
        (g ((i + 1) / (n + 1 : ℕ))).2 - (g (i / (n + 1 : ℕ))).2 := by
    intro i hi
    have hi' : i < n + 1 := Finset.mem_range.1 hi
    set a : ℝ := i / (n + 1 : ℕ)
    set b : ℝ := (i + 1) / (n + 1 : ℕ)
    have ha0 : 0 ≤ a := by positivity
    have hab : b - a = 1 / (n + 1 : ℕ) := by
      simp only [a, b]
      rw [← sub_div]
      ring
    have hb1 : b ≤ 1 := by
      simp only [b]
      rw [div_le_one (by exact_mod_cast hn0)]
      exact_mod_cast hi'
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℕ) := by positivity
    have hab_le : a ≤ b := by linarith
    have h1n : (1 : ℝ) / (n + 1 : ℕ) < δ := by
      push_cast
      exact hn
    obtain ⟨⟨S, U, h, c, hU, hp, rfl⟩, hS⟩ := hball a ⟨ha0, by linarith⟩
    have hin : ∀ t, a ≤ t → t ≤ b → g t ∈ sheet U h c := fun t h1 h2 => by
      apply hS
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hpt : ∀ z, a ≤ (1 - par z) * a + par z * b ∧ (1 - par z) * a + par z * b ≤ b := fun z => by
      obtain ⟨p0, p1⟩ := par_mem z
      constructor
      · nlinarith [mul_nonneg p0 (sub_nonneg.2 hab_le)]
      · nlinarith [mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 hab_le)]
    have hφp := hp (restr σT a b) fun z => by
      rw [toSSetObjEquiv_apply_eq, sing_restr, hsT]
      exact (hin _ (hpt _).1 (hpt _).2).1
    rw [hφp, tgt, src, sing_restr_one, sing_restr_zero, hsT, hsT]
    have h1 := (hin b (by linarith) le_rfl).2
    have h0 := (hin a le_rfl (by linarith)).2
    change (g b).2 = h (g b).1 + c at h1
    change (g a).2 = h (g a).1 + c at h0
    change h (g b).1 - h (g a).1 = (g b).2 - (g a).2
    rw [h1, h0]
    ring
  rw [Finset.sum_congr rfl hpiece]
  have htel := Finset.sum_range_sub (fun i : ℕ => ((g ((i : ℝ) / ((n + 1 : ℕ) : ℝ))).2 : k)) (n + 1)
  have e1 : ((n + 1 : ℕ) : ℝ) / (n + 1 : ℕ) = 1 := div_self (by exact_mod_cast hn0.ne')
  simp only [Nat.cast_succ, Nat.cast_zero, zero_div] at htel ⊢
  rw [htel]
  have e1' : ((n : ℝ) + 1) / ((n : ℝ) + 1) = 1 := div_self (by positivity)
  rw [e1']
  simp only [g, ptI_one, ptI_zero]
  exact congrArg₂ (fun x y : Tors φ => x.2 - y.2) (toSSetObjEquivSet_vertex σ 1)
    (toSSetObjEquivSet_vertex σ 0)

include hprim in
/-- **The torsor projection kills the class of `φ`.** -/
theorem torsProj_kills (ψ : (simpD k (toSSet.obj T) (0 + 1)).ker) (hψ : ψ.1 = φ) :
    Hmap k (toSSet.map (torsHom φ hprim)) (0 + 1) (cls ψ) = 0 := by
  subst hψ
  rw [Hmap_cls, cls_eq_zero_iff]
  refine ⟨fun v => (toSSetObj₀Equiv v).2, funext fun σ => ?_⟩
  change ψ.1 ((toSSet.map (torsHom ψ.1 hprim)).app _ σ) = _
  rw [torsProj_pullback_eval ψ.1 hprim ψ.2 σ, Diag.simpD_apply', Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  have e0 : toSSetObj₀Equiv ((toSSet.obj (torsTop ψ.1)).δ 0 σ) =
      sing σ (Convexity.StdSimplex.single 1) :=
    pt_δ σ 0
  have e1 : toSSetObj₀Equiv ((toSSet.obj (torsTop ψ.1)).δ 1 σ) =
      sing σ (Convexity.StdSimplex.single 0) :=
    pt_δ σ 1
  rw [e0, e1]
  abel

end Artin

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace Artin

open SheafCech ConstCoh Realization

variable {k : Type} [Field k] {T : TopCat.{0}}

/-- The inclusion of a subspace. -/
abbrev subIncl (N : Set T) : TopCat.of N ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- **A local primitive on a subspace with vanishing `H¹`.** -/
lemma isPrim_of_vanishing (ψ : (simpD k (toSSet.obj T) (0 + 1)).ker) {N : Set T}
    (hN : ∀ d : H k (toSSet.obj (TopCat.of N)) (0 + 1), d = 0) : ∃ h : T → k, IsPrim ψ.1 N h := by
  have hz := hN (Hmap k (toSSet.map (subIncl N)) (0 + 1) (cls ψ))
  rw [Hmap_cls, cls_eq_zero_iff] at hz
  obtain ⟨ζ, hζ⟩ := hz
  classical
  refine ⟨fun y => if hy : y ∈ N then ζ (toSSetObj₀Equiv.symm ⟨y, hy⟩) else 0, fun σ hσ => ?_⟩
  let σN : (toSSet.obj (TopCat.of N)) _⦋1⦌ := ((TopCat.of N).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨fun z => ⟨sing σ z, hσ z⟩, (sing σ).continuous.subtype_mk _⟩
  have hincl : (toSSet.map (subIncl N)).app _ σN = σ := by
    apply sing_injective
    intro z
    rfl
  have hs : ∀ z, sing σN z = ⟨sing σ z, hσ z⟩ := fun z => by
    change ((TopCat.of N).toSSetObjEquiv (op ⦋1⦌)) (((TopCat.of N).toSSetObjEquiv (op ⦋1⦌)).symm _) z = _
    rw [Equiv.apply_symm_apply]
    rfl
  have e := congrFun hζ σN
  change ψ.1 ((toSSet.map (subIncl N)).app _ σN) = _ at e
  rw [hincl, Diag.simpD_apply', Fin.sum_univ_two] at e
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at e
  have d0 : (toSSet.obj (TopCat.of N)).δ 0 σN =
      (toSSetObj₀Equiv (X := TopCat.of N)).symm (⟨tgt σ, hσ _⟩ : N) := by
    rw [Equiv.eq_symm_apply]
    change pt _ = _
    rw [pt_δ, hs]
    rfl
  have d1 : (toSSet.obj (TopCat.of N)).δ 1 σN =
      (toSSetObj₀Equiv (X := TopCat.of N)).symm (⟨src σ, hσ _⟩ : N) := by
    rw [Equiv.eq_symm_apply]
    change pt _ = _
    rw [pt_δ, hs]
    rfl
  rw [e, d0, d1]
  simp only [hσ, ↓reduceDIte]
  abel

variable [LocallyPathConnectedSpace T]

/-- **Singular `H¹` classes are killed by covering maps**, on a locally path-connected space where
every point has a neighbourhood with vanishing `H¹`. The covering is surjective with every fibre in
bijection with `k`. -/
theorem exists_covering_killing
    (hloc : ∀ x : T, ∃ N ∈ 𝓝 x, ∀ d : H k (toSSet.obj (TopCat.of N)) 1, d = 0)
    (c : H k (toSSet.obj T) 1) :
    ∃ (E : TopCat.{0}) (π : E ⟶ T), IsCoveringMap π ∧ Function.Surjective π ∧
      (∀ x : T, Nonempty (π ⁻¹' {x} ≃ k)) ∧ Hmap k (toSSet.map π) 1 c = 0 := by
  obtain ⟨ψ, rfl⟩ := cls_surj (m := 0) c
  have hprim : ∀ x : T, ∃ (U : Set T) (h : T → k), IsOpen U ∧ x ∈ U ∧ IsPrim ψ.1 U h := by
    intro x
    obtain ⟨N, hN, hv⟩ := hloc x
    obtain ⟨h, hp⟩ := isPrim_of_vanishing ψ hv
    exact ⟨interior N, h, isOpen_interior, mem_interior_iff_mem_nhds.2 hN,
      hp.mono _ interior_subset⟩
  have hfib : ∀ x : T, Nonempty (torsHom ψ.1 hprim ⁻¹' {x} ≃ k) := fun x => by
    refine ⟨⟨fun e => e.1.2, fun a => ⟨(x, a), rfl⟩, fun e => ?_, fun _ => rfl⟩⟩
    exact Subtype.ext (Prod.ext e.2.symm rfl)
  exact ⟨torsTop ψ.1, torsHom ψ.1 hprim, isCoveringMap_torsProj ψ.1 hprim, fun x => ⟨(x, 0), rfl⟩,
    hfib, torsProj_kills ψ.1 hprim ψ rfl⟩

end Artin

end StableAdams.EtaleHomotopyType
