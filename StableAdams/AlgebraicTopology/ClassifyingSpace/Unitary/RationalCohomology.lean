module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.SphereBundle
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.MatrixTorusGrading
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.NormalizerComparison
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.NormalizerCohomology
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.KroneckerDuality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational cohomology of `B_sing U(ι)`

For every finite `ι` (including the empty type):

* `H_odd(B_sing U(ι); ℚ) = 0` and every `H_p` is finite dimensional;
* restriction to the compact torus `r : H^{2k}(B_sing U(ι)) → H^{2k}(B_sing T_ι)` is injective;
* every elementary symmetric polynomial `e_k` (`1 ≤ k ≤ |ι|`) is a restricted class.

The proof is by induction on `|ι|` through the sphere bundle `B(U(ι), S(ℂ^ι))`: the stabilizer
`U(κ)` of `e_{i₀}` controls the bundle, the Euler class detected on the torus
gives `e_{|ι|}`, the lower `e_k` lift from `U(κ)`, and injectivity follows from the dimension bound
of the two-row spectral sequence and multiplication by the Euler class.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace StableAdams.ConnectiveComplexKTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `B_sing T_ι ⟶ B_sing U(ι)`. -/
abbrev psiMap (ι : Type) [Fintype ι] [DecidableEq ι] : singBar (torusU ι) ⟶ BU ι :=
  singBarMap (torusU ι).subtype continuous_subtype_val

/-- Restriction to the torus on even cohomology. -/
abbrev rT (ι : Type) [Fintype ι] [DecidableEq ι] : EvenCoh (BU ι) →+* EvenCoh (singBar (torusU ι)) :=
  evMap (psiMap ι)

/-- The facts proved by induction. -/
structure BUFacts (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  odd : ∀ k, IsZero (ratH (BU ι) (2 * k + 1))
  fin : ∀ p, FiniteDimensional ℚ (ratH (BU ι) p)
  inj : ∀ k, Function.Injective (HQmap (psiMap ι) (2 * k)).hom
  gen : ∀ k, 1 ≤ k → k ≤ Fintype.card ι →
    ∃ a : HQ (BU ι) (2 * k), rT ι (evOf _ k a) = TU ι (esymm ι ℚ k)

/-! ### General facts -/

/-- `B_sing T_ι ⟶ B_sing N_ι ⟶ B_sing U(ι)`. -/
abbrev sMap (ι : Type) [Fintype ι] [DecidableEq ι] : singBar (uLift ι).N ⟶ BU ι :=
  singBarMap (uLift ι).N.subtype continuous_subtype_val

theorem psiMap_eq : psiMap ι = torusInclBar ι ≫ sMap ι :=
  (singBarMap_congr (MonoidHom.ext fun _ => rfl) _
    ((continuous_subtype_val (p := fun x => x ∈ (uLift ι).N)).comp (continuous_torusInclN ι))).trans
    (singBarMap_comp (torusInclN ι) (continuous_torusInclN ι) (uLift ι).N.subtype
      continuous_subtype_val)

theorem rT_eq (x : EvenCoh (BU ι)) : rT ι x = resEv ι (evMap (sMap ι) x) := by
  rw [rT, psiMap_eq, evMap_comp]

theorem rT_symmetric (x : EvenCoh (BU ι)) :
    (TU ι).symm (rT ι x) ∈ symmetricSubalgebra ι ℚ := by
  rw [rT_eq]
  exact resEv_mem_symmetric ι _

theorem rT_injective_of (h : ∀ k, Function.Injective (HQmap (psiMap ι) (2 * k)).hom) :
    Function.Injective (rT ι) := by
  intro x y hxy
  refine DFinsupp.ext fun k => h k ?_
  have := congrArg (fun z : EvenCoh (singBar (torusU ι)) => z k) hxy
  simp only [evMap_apply_component] at this
  exact this

theorem evOf_injective (K : SSet.{0}) (k : ℕ) : Function.Injective (evOf K k) :=
  DirectSum.of_injective (β := EvC K) k

theorem isHomogeneous_esymm' (κ : Type) [Fintype κ] (k : ℕ) :
    (esymm κ ℚ k).IsHomogeneous k := by
  rw [esymm]
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have h := IsHomogeneous.prod t (fun i => (X i : MvPolynomial κ ℚ)) (fun _ => 1)
    fun i _ => isHomogeneous_X ℚ i
  rw [Finset.sum_const, smul_eq_mul, mul_one, (Finset.mem_powersetCard.1 ht).2] at h
  exact h

/-- The torus cohomology has no zero divisors. -/
theorem TU_mul_eq_zero {x y : EvenCoh (singBar (torusU ι))} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h' : (TU ι).symm x * (TU ι).symm y = 0 := by rw [← map_mul, h, map_zero]
  rcases mul_eq_zero.1 h' with h1 | h1
  · left; simpa using congrArg (TU ι) h1
  · right; simpa using congrArg (TU ι) h1

/-! ### Rank zero -/

theorem torusU_eq_top_of_subsingleton [Subsingleton ι] : torusU ι = ⊤ := by
  refine eq_top_iff.2 fun u _ => (mem_torusU_iff u).2 fun i j h => absurd (Subsingleton.elim i j) h

theorem buFacts_of_subsingleton [Subsingleton ι] : BUFacts ι := by
  have hiso : IsIso (psiMap ι) :=
    isIso_singBarMap_subtype_of_eq_top _ torusU_eq_top_of_subsingleton
  let e := asIso (psiMap ι)
  let eT := ratHMapIso (singBarIsoOfMulEquiv (torusUCircleEquiv ι) (continuous_torusUCircleEquiv ι)
    (continuous_torusUCircleEquiv_symm ι))
  refine ⟨fun k => ?_, fun p => ?_, fun k => ?_, fun k hk hk' => ?_⟩
  · have h := finrank_ratH_torusUBar ι (2 * k + 1)
    rw [ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))] at h
    have : Module.Finite ℚ (ratH (singBar (torusU ι)) (2 * k + 1)) :=
      Module.Finite.equiv (eT (2 * k + 1)).symm.toLinearEquiv
    have hs : Subsingleton (ratH (singBar (torusU ι)) (2 * k + 1)) :=
      (Module.finrank_eq_zero_iff_of_free ℚ _).1 h
    exact (ModuleCat.isZero_of_subsingleton _).of_iso (ratHMapIso e (2 * k + 1)).symm
  · have : Module.Finite ℚ (ratH (singBar (torusU ι)) p) :=
      Module.Finite.equiv (eT p).symm.toLinearEquiv
    exact Module.Finite.equiv (ratHMapIso e p).toLinearEquiv
  · intro a b h
    have h' := congrArg (HQmap e.inv (2 * k)).hom h
    change (HQmap e.hom (2 * k) ≫ HQmap e.inv (2 * k)) a =
      (HQmap e.hom (2 * k) ≫ HQmap e.inv (2 * k)) b at h'
    rwa [← HQmap_comp, e.inv_hom_id, HQmap_id] at h'
  · obtain ⟨b, hb⟩ := isDeg_TU_of_isHomogeneous (ι := ι) (isHomogeneous_esymm' ι k)
    refine ⟨HQmap e.inv (2 * k) b, ?_⟩
    rw [evMap_evOf, hb]
    congr 1
    change (HQmap e.inv (2 * k) ≫ HQmap e.hom (2 * k)) b = b
    rw [← HQmap_comp, e.hom_inv_id, HQmap_id]
    rfl

/-! ### The induction step -/

section Step

variable (i₀ : ι) (c : ℕ) (hc : Fintype.card ι = c + 1) (hκ : BUFacts (Kap i₀))

/-- The square `T_κ → T_ι → U(ι)` and `T_κ → U(κ) → U(ι)`. -/
theorem torus_square : singBarMap (extT i₀) (continuous_extT i₀) ≫ psiMap ι =
    psiMap (Kap i₀) ≫ jMap i₀ :=
  (singBarMap_comp (extT i₀) (continuous_extT i₀) (torusU ι).subtype continuous_subtype_val).symm.trans
    ((singBarMap_congr (extT_subtype i₀) _ ((continuous_extU i₀).comp continuous_subtype_val)).trans
      (singBarMap_comp (torusU (Kap i₀)).subtype continuous_subtype_val (extU i₀)
        (continuous_extU i₀)))

theorem torusRes_rT (x : EvenCoh (BU ι)) :
    torusRes i₀ (rT ι x) = rT (Kap i₀) (evMap (jMap i₀) x) := by
  rw [torusRes, rT, rT, ← evMap_comp, ← evMap_comp, torus_square]

theorem HQmap_torus_square (n : ℕ) (a : HQ (BU ι) n) :
    HQmap (singBarMap (extT i₀) (continuous_extT i₀)) n (HQmap (psiMap ι) n a) =
      HQmap (psiMap (Kap i₀)) n (HQmap (jMap i₀) n a) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← HQmap_comp, ← HQmap_comp,
    torus_square]

include hc hκ in
theorem step_odd : ∀ k, IsZero (ratH (BU ι) (2 * k + 1)) :=
  isZero_BU_odd_of i₀ c hc hκ.odd

include hc hκ in
theorem step_fin : ∀ p, FiniteDimensional ℚ (ratH (BU ι) p) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have := hκ.fin p
    exact (finrank_BU_le i₀ c hc p fun a ha => ih a (by omega)).1

include hc hκ in
theorem step_jSurj (p : ℕ) : Function.Surjective (HQmap (jMap i₀) p).hom := by
  refine HQmap_surjective_of_injective _ ?_
  have := mono_j i₀ c hc (step_odd i₀ c hc hκ) hκ.odd p
  exact (ModuleCat.mono_iff_injective _).1 this

include hc hκ in
/-- The kernel of `j^*` is small. -/
theorem step_finrank_ker (p : ℕ) :
    Module.finrank ℚ (LinearMap.ker (HQmap (jMap i₀) p).hom) ≤
      if 2 * c + 1 + 1 ≤ p then Module.finrank ℚ (HQ (BU ι) (p - (2 * c + 1 + 1))) else 0 := by
  have hf := step_fin i₀ c hc hκ
  have hfp : FiniteDimensional ℚ (HoQ (BU ι) p) := hf p
  have hκp : FiniteDimensional ℚ (HoQ (BU (Kap i₀)) p) := hκ.fin p
  haveI := finite_HQ_of (K := BU ι) p
  have h1 := LinearMap.finrank_range_add_finrank_ker (HQmap (jMap i₀) p).hom
  rw [LinearMap.range_eq_top.2 (step_jSurj i₀ c hc hκ p), finrank_top, finrank_HQ_of,
    finrank_HQ_of] at h1
  have hb := (finrank_BU_le i₀ c hc p fun a _ => hf a).2
  change Module.finrank ℚ (HoQ (BU ι) p) ≤ Module.finrank ℚ (HoQ (BU (Kap i₀)) p) +
    if 2 * c + 1 + 1 ≤ p then Module.finrank ℚ (HoQ (BU ι) (p - (2 * c + 1 + 1))) else 0 at hb
  split_ifs with hp
  · have : FiniteDimensional ℚ (HoQ (BU ι) (p - (2 * c + 1 + 1))) := hf _
    rw [ite_eq_left hp] at hb
    rw [finrank_HQ_of]
    omega
  · rw [ite_eq_right hp] at hb
    omega

include hc in
/-- **The Euler class in cohomology.** -/
theorem step_euler : ∃ ε : HQ (BU ι) (2 * (c + 1)),
    HQmap (jMap i₀) (2 * (c + 1)) ε = 0 ∧ HQmap (psiMap ι) (2 * (c + 1)) ε ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_euler i₀ c hc
  have hy : HoMap (psiMap ι) (2 * c + 1 + 1) x ∉ LinearMap.range (HoMap (jMap i₀) (2 * c + 1 + 1)).hom := by
    rintro ⟨z, hz⟩
    exact hx z hz
  obtain ⟨ε, h1, h2⟩ := exists_HQ_of_not_mem_range (jMap i₀) _ hy
  refine ⟨ε, h1, fun h => h2 ?_⟩
  rw [pairQ_push]
  change pairQ (HQmap (psiMap ι) (2 * (c + 1)) ε) x = 0
  rw [h, pairQ, map_zero]
  rfl

include hc in
theorem card_kap : Fintype.card (Kap i₀) = c := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]
  omega

theorem TU_symm_isHomogeneous {k : ℕ} (a : HQ (BU ι) (2 * k)) :
    ((TU ι).symm (rT ι (evOf _ k a))).IsHomogeneous k := by
  refine isHomogeneous_of_isDeg ?_
  rw [AlgEquiv.apply_symm_apply]
  exact isDeg_evMap _ ⟨a, rfl⟩

theorem resPoly_TU_symm_rT (x : EvenCoh (BU ι)) :
    resPoly i₀ ((TU ι).symm (rT ι x)) = (TU (Kap i₀)).symm (rT (Kap i₀) (evMap (jMap i₀) x)) := by
  apply (TU (Kap i₀)).injective
  rw [AlgEquiv.apply_symm_apply, ← torusRes_eq, AlgEquiv.apply_symm_apply, torusRes_rT]

include i₀ hc in
/-- **The top generator** `e_{|ι|}`. -/
theorem step_gen_top : ∃ a : HQ (BU ι) (2 * (c + 1)),
    rT ι (evOf _ (c + 1) a) = TU ι (esymm ι ℚ (c + 1)) := by
  obtain ⟨ε, hj, hψ⟩ := step_euler i₀ c hc
  set E := evOf (BU ι) (c + 1) ε
  have hE0 : rT ι E ≠ 0 := by
    rw [evMap_evOf]
    intro h
    exact hψ (evOf_injective _ _ (h.trans (map_zero _).symm))
  set h := (TU ι).symm (rT ι E)
  have hsym : h.IsSymmetric := rT_symmetric E
  have hhom : h.IsHomogeneous (Fintype.card ι) := by
    rw [hc]; exact TU_symm_isHomogeneous ε
  have hres : resPoly i₀ h = 0 := by
    rw [resPoly_TU_symm_rT, evMap_evOf, hj]
    change (TU (Kap i₀)).symm (rT (Kap i₀) (DirectSum.of _ (c + 1) 0)) = 0
    rw [map_zero, map_zero, map_zero]
  have heq := eq_smul_esymm_of_sym hsym hres hhom
  set l := h.coeff (onesF ι)
  have hl : l ≠ 0 := by
    intro hl0
    apply hE0
    have : h = 0 := by rw [heq, hl0, C_0, zero_mul]
    rw [← AlgEquiv.apply_symm_apply (TU ι) (rT ι E)]
    change TU ι h = 0
    rw [this, map_zero]
  refine ⟨l⁻¹ • ε, ?_⟩
  have hsm : evOf (BU ι) (c + 1) (l⁻¹ • ε) = l⁻¹ • E := DirectSum.of_smul _ _ _ _
  rw [hsm, map_rat_smul, ← AlgEquiv.apply_symm_apply (TU ι) (rT ι E)]
  change l⁻¹ • TU ι h = _
  rw [heq, hc, ← map_smul, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hl, C_1, one_mul]

include i₀ hc hκ in
/-- **The lower generators** `e_k`, `k ≤ |κ|`, lift from `U(κ)`. -/
theorem step_gen_low (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ c) : ∃ a : HQ (BU ι) (2 * k),
    rT ι (evOf _ k a) = TU ι (esymm ι ℚ k) := by
  obtain ⟨w, hw⟩ := hκ.gen k hk1 (by rw [card_kap i₀ c hc]; exact hk)
  obtain ⟨v, hv⟩ := step_jSurj i₀ c hc hκ (2 * k) w
  refine ⟨v, ?_⟩
  set h := (TU ι).symm (rT ι (evOf _ k v)) - esymm ι ℚ k
  have hsym : h.IsSymmetric :=
    (symmetricSubalgebra ι ℚ).sub_mem (rT_symmetric _) (esymm_isSymmetric ι ℚ k)
  have hhom : h.IsHomogeneous k :=
    (TU_symm_isHomogeneous v).sub (isHomogeneous_esymm' ι k)
  have hres : resPoly i₀ h = 0 := by
    rw [map_sub, resPoly_TU_symm_rT, evMap_evOf]
    change (TU (Kap i₀)).symm (rT (Kap i₀) (evOf _ k ((HQmap (jMap i₀) (2 * k)).hom v))) - _ = 0
    rw [hv, hw, AlgEquiv.symm_apply_apply, resPoly_esymm, sub_self]
  have h0 := eq_zero_of_sym hsym hres hhom (by omega)
  rw [sub_eq_zero] at h0
  rw [← h0, AlgEquiv.apply_symm_apply]

include hc hκ in
/-- **Restriction to the torus is injective.** -/
theorem step_inj : ∀ k, Function.Injective (HQmap (psiMap ι) (2 * k)).hom := by
  obtain ⟨ε, hj, hψ⟩ := step_euler i₀ c hc
  have hf := step_fin i₀ c hc hκ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have hja : HQmap (jMap i₀) (2 * k) a = 0 := by
    refine hκ.inj k ?_
    change HQmap (psiMap (Kap i₀)) (2 * k) (HQmap (jMap i₀) (2 * k) a) =
      HQmap (psiMap (Kap i₀)) (2 * k) 0
    rw [← HQmap_torus_square, show (HQmap (psiMap ι) (2 * k)) a = 0 from ha, map_zero, map_zero]
  have hker : a ∈ LinearMap.ker (HQmap (jMap i₀) (2 * k)).hom := hja
  have hb := step_finrank_ker i₀ c hc hκ (2 * k)
  haveI := finite_HQ_of (K := BU ι) (2 * k)
  by_cases hk : k < c + 1
  · rw [ite_eq_right (by omega)] at hb
    have h0 := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hb)
    rw [h0] at hker
    exact hker
  · obtain ⟨k', rfl⟩ : ∃ k', k = (c + 1) + k' := ⟨k - (c + 1), by omega⟩
    rw [ite_eq_left (by omega), show 2 * (c + 1 + k') - (2 * c + 1 + 1) = 2 * k' by omega] at hb
    haveI := finite_HQ_of (K := BU ι) (2 * k')
    let μ : HQ (BU ι) (2 * k') →ₗ[ℚ] HQ (BU ι) (2 * (c + 1 + k')) :=
      cupQ (BU ι) (2 * (c + 1)) (2 * k') (2 * (c + 1 + k')) (by ring) ε
    have hμker : ∀ z, μ z ∈ LinearMap.ker (HQmap (jMap i₀) (2 * (c + 1 + k'))).hom := fun z => by
      change HQmap (jMap i₀) _ (cupQ (BU ι) _ _ _ _ ε z) = 0
      rw [← cupQ_naturality, show (HQmap (jMap i₀) (2 * (c + 1))) ε = 0 from hj,
        LinearMap.map_zero₂]
    have key : ∀ z, HQmap (psiMap ι) _ (μ z) = 0 → z = 0 := fun z hz => by
      change HQmap (psiMap ι) _ (cupQ (BU ι) _ _ _ _ ε z) = 0 at hz
      rw [← cupQ_naturality] at hz
      have hm := evOf_cupQ' (K := singBar (torusU ι)) (i := c + 1) (j := k') (k := c + 1 + k')
        rfl (by ring) (HQmap (psiMap ι) _ ε) (HQmap (psiMap ι) _ z)
      rw [hz] at hm
      have hm' : evOf (singBar (torusU ι)) (c + 1) (HQmap (psiMap ι) _ ε) *
          evOf (singBar (torusU ι)) k' (HQmap (psiMap ι) _ z) = 0 := hm.trans (map_zero _)
      rcases TU_mul_eq_zero hm' with h1 | h1
      · exact absurd (evOf_injective _ _ (h1.trans (map_zero _).symm)) hψ
      · exact ih k' (by omega) (show (HQmap (psiMap ι) (2 * k')) z = (HQmap (psiMap ι) (2 * k')) 0
          by rw [map_zero]; exact evOf_injective _ _ (h1.trans (map_zero _).symm))
    let μ' := μ.codRestrict _ hμker
    have hinj : Function.Injective μ' := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => key z ?_
      have : μ z = 0 := congrArg Subtype.val hz
      rw [this, map_zero]
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have heq : Module.finrank ℚ (HQ (BU ι) (2 * k')) =
        Module.finrank ℚ (LinearMap.ker (HQmap (jMap i₀) (2 * (c + 1 + k'))).hom) := by omega
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj
    obtain ⟨z, hz⟩ := hsurj ⟨a, hker⟩
    have hza : μ z = a := congrArg Subtype.val hz
    have hz0 := key z (by rw [hza]; exact ha)
    rw [← hza, hz0, map_zero]

end Step

/-- **The induction step.** -/
theorem buFacts_step (i₀ : ι) (c : ℕ) (hc : Fintype.card ι = c + 1) (hκ : BUFacts (Kap i₀)) :
    BUFacts ι where
  odd := step_odd i₀ c hc hκ
  fin := step_fin i₀ c hc hκ
  inj := step_inj i₀ c hc hκ
  gen k hk1 hk := by
    rcases Nat.lt_or_ge k (c + 1) with h | h
    · exact step_gen_low i₀ c hc hκ k hk1 (by omega)
    · obtain rfl : k = c + 1 := by omega
      exact step_gen_top i₀ c hc

/-- **The facts hold for every finite index type**, including the empty one. -/
theorem buFacts : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    BUFacts ι := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
    exact buFacts_of_subsingleton
  | succ c ih =>
    intro ι _ _ h
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i₀⟩ := this
    exact buFacts_step i₀ c h (ih (Kap i₀) (card_kap i₀ c h))

theorem buFacts' (ι : Type) [Fintype ι] [DecidableEq ι] : BUFacts ι :=
  buFacts _ ι rfl

/-! ### Consequences -/

/-- **Restriction to the torus is injective** on `H^*(B_sing U(ι); ℚ)`. -/
theorem rT_injective (ι : Type) [Fintype ι] [DecidableEq ι] : Function.Injective (rT ι) :=
  rT_injective_of (buFacts' ι).inj

/-- **The image of restriction is exactly the symmetric polynomials.** -/
theorem mem_range_rT_iff (ι : Type) [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℚ) :
    (∃ x, rT ι x = TU ι p) ↔ p.IsSymmetric := by
  constructor
  · rintro ⟨x, hx⟩
    have := rT_symmetric x
    rwa [hx, AlgEquiv.symm_apply_apply] at this
  · intro hp
    let S : Subalgebra ℚ (MvPolynomial ι ℚ) :=
      ((rT ι).toRatAlgHom.range).comap (TU ι).toAlgHom
    have hS := symmetric_le_of_esymm_mem S (fun k hk1 hk => by
      obtain ⟨a, ha⟩ := (buFacts' ι).gen k hk1 hk
      exact ⟨evOf _ k a, ha⟩) hp
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, hx⟩

/-- **The compact normalizer comparison on even cohomology**: restriction along `N_ι^c ⊂ U(ι)` is
a ring isomorphism `H^*(B_sing U(ι); ℚ) ≅ H^*(B_sing N_ι^c; ℚ)`. -/
theorem evMap_sMap_bijective (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Bijective (evMap (sMap ι)) := by
  refine ⟨fun x y h => rT_injective ι (by rw [rT_eq, rT_eq, h]), fun y => ?_⟩
  have hy := resEv_mem_symmetric ι y
  obtain ⟨x, hx⟩ := (mem_range_rT_iff ι _).2 hy
  rw [AlgEquiv.apply_symm_apply, rT_eq] at hx
  exact ⟨x, resEv_injective ι hx⟩

/-- Restriction `H^n(B_sing U(ι); ℚ) → H^n(B_sing N_ι^c; ℚ)` is bijective in every degree. -/
theorem HQmap_sMap_bijective (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Function.Bijective (HQmap (sMap ι) n).hom := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨hinj, hsurj⟩ := evMap_sMap_bijective ι
    refine ⟨fun a b h => evOf_injective _ k (hinj ?_), fun b => ?_⟩
    · rw [evMap_evOf, evMap_evOf]; exact congrArg _ h
    · obtain ⟨x, hx⟩ := hsurj (evOf _ k b)
      refine ⟨x k, ?_⟩
      have := congrArg (fun z : EvenCoh (singBar (uLift ι).N) => z k) hx
      simp only [evMap_apply_component] at this
      rw [this]
      exact DirectSum.of_eq_same _ _
  · have h1 := HQ_eq_zero_of (2 * k + 1) ((buFacts' ι).odd k)
    have h2 := HQ_normalizerBar_odd_eq_zero ι k
    exact ⟨fun a b _ => by rw [h1 a, h1 b], fun b => ⟨0, by rw [h2 b, map_zero]⟩⟩

/-- **The compact normalizer comparison**: `B_sing N_ι^c ⟶ B_sing U(ι)`, induced by the inclusion,
is a rational homology isomorphism in every degree, for every finite `ι`. -/
theorem isIso_homologyMap_sMap (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    IsIso (SSet.homologyMap (sMap ι) ratCoeff n) := by
  have hb := HQmap_sMap_bijective ι n
  let f := (HoMap (sMap ι) n).hom
  have hd : ∀ α, kronDual n _ (HQmap (sMap ι) n α) = f.dualMap (kronDual n _ α) :=
    fun α => kronDual_HQmap (sMap ι) α
  have hdual : Function.Bijective f.dualMap := by
    have : ⇑f.dualMap = (kronDual n _) ∘ (HQmap (sMap ι) n).hom ∘ (kronDual n _).symm := by
      funext φ
      simp only [Function.comp_apply, hd, LinearEquiv.apply_symm_apply]
    rw [this]
    exact (kronDual n _).bijective.comp (hb.comp (kronDual n _).symm.bijective)
  have hinj : Function.Injective f := LinearMap.dualMap_surjective_iff.1 hdual.2
  have hsurj : Function.Surjective f := LinearMap.dualMap_injective_iff.1 hdual.1
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩

/-- **The compact rational normalizer comparison in every rank** `n ≥ 0`. -/
theorem isIso_homology_compactNormalizerBarMap (n k : ℕ) :
    IsIso (SSet.homologyMap (compactNormalizerBarMap n) ratCoeff k) :=
  isIso_homologyMap_sMap (Fin n) k

/-- **The base clause of the rational normalizer comparison in every rank**: `B_sing N_n ⟶
B_sing GL_n`, induced by the inclusion, is a rational homology isomorphism in every degree. -/
theorem isIso_homology_normalizerBarMap (n k : ℕ) :
    IsIso (SSet.homologyMap (normalizerBarMap n) ratCoeff k) :=
  (isIso_homology_normalizerBarMap_iff n k).2 (isIso_homology_compactNormalizerBarMap n k)

end StableAdams.ConnectiveComplexKTheory
