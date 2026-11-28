module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplexConnectingMap

@[expose] public section

/-!
# Homology of a degreewise direct sum

Let `K i` (`i : ι`) and `G` be chain complexes of `R`-modules and `φ i : K i ⟶ G` chain maps such
that in every degree `n` the induced map `⨁ i, (K i)_n ⟶ G_n` is bijective. Then the induced map
`⨁ i, H_n(K i) ⟶ H_n(G)` is bijective (`sumHomology_bijective`), and `sumHomologyEquiv` is the
resulting linear equivalence, sending `lof i [z]` to `[φ i z]`.
-/

open CategoryTheory Limits

universe u v

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable {R : Type u} [CommRing R] {ι : Type v} [DecidableEq ι]
  (K : ι → ChainComplex (ModuleCat.{u} R) ℕ) (G : ChainComplex (ModuleCat.{u} R) ℕ)
  (φ : ∀ i, K i ⟶ G)

/-- The degreewise map `⨁ i, (K i)_n ⟶ G_n`. -/
noncomputable def sumX (n : ℕ) : (DirectSum ι fun i => (K i).X n) →ₗ[R] G.X n :=
  DirectSum.toModule R ι _ fun i => ((φ i).f n).hom

/-- The map `⨁ i, H_n(K i) ⟶ H_n(G)`. -/
noncomputable def sumHomology (n : ℕ) :
    (DirectSum ι fun i => (K i).homology n) →ₗ[R] G.homology n :=
  DirectSum.toModule R ι _ fun i => (HomologicalComplex.homologyMap (φ i) n).hom

@[simp]
lemma sumX_lof (n : ℕ) (i : ι) (x : (K i).X n) :
    sumX K G φ n (DirectSum.lof R ι _ i x) = ((φ i).f n).hom x := by
  simp only [sumX, DirectSum.toModule_lof]

@[simp]
lemma sumHomology_lof (n : ℕ) (i : ι) (x : (K i).homology n) :
    sumHomology K G φ n (DirectSum.lof R ι _ i x) =
      (HomologicalComplex.homologyMap (φ i) n).hom x := by
  simp only [sumHomology, DirectSum.toModule_lof]

lemma hom_comm_apply {A B : ChainComplex (ModuleCat.{u} R) ℕ} (f : A ⟶ B) (i j : ℕ)
    (x : A.X i) : (f.f j).hom ((A.d i j).hom x) = (B.d i j).hom ((f.f i).hom x) := by
  have h := congrArg (fun g => ModuleCat.Hom.hom g x) (f.comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
  exact h.symm

lemma sumX_lmap_d (i j : ℕ) (w : DirectSum ι fun k => (K k).X i) :
    sumX K G φ j (DirectSum.lmap (fun k => ((K k).d i j).hom) w) =
      (G.d i j).hom (sumX K G φ i w) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of k x =>
    rw [← DirectSum.lof_eq_of R, DirectSum.lmap_lof, sumX_lof, sumX_lof, hom_comm_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable (hφ : ∀ n, Function.Bijective (sumX K G φ n))

/-- The degreewise inverse `G_n ≃ ⨁ i, (K i)_n`. -/
noncomputable def sumXEquiv (n : ℕ) : (DirectSum ι fun i => (K i).X n) ≃ₗ[R] G.X n :=
  LinearEquiv.ofBijective _ (hφ n)

lemma sumXEquiv_symm_d (i j : ℕ) (g : G.X i) :
    (sumXEquiv K G φ hφ j).symm ((G.d i j).hom g) =
      DirectSum.lmap (fun k => ((K k).d i j).hom) ((sumXEquiv K G φ hφ i).symm g) := by
  apply (sumXEquiv K G φ hφ j).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = sumX K G φ j _
  rw [sumX_lmap_d]
  exact congrArg _ ((sumXEquiv K G φ hφ i).apply_symm_apply g).symm

/-- The projection `G ⟶ K j`. -/
noncomputable def sumProj (j : ι) : G ⟶ K j where
  f n := ModuleCat.ofHom (DirectSum.component R ι _ j ∘ₗ (sumXEquiv K G φ hφ n).symm.toLinearMap)
  comm' i i' _ := by
    ext g
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    rw [sumXEquiv_symm_d]
    rfl

lemma sumXEquiv_symm_lof (n : ℕ) (i : ι) (x : (K i).X n) :
    (sumXEquiv K G φ hφ n).symm (((φ i).f n).hom x) = DirectSum.lof R ι _ i x := by
  rw [LinearEquiv.symm_apply_eq]
  exact (sumX_lof K G φ n i x).symm

lemma comp_sumProj_self (i : ι) : φ i ≫ sumProj K G φ hφ i = 𝟙 _ := by
  ext n x
  change DirectSum.component R ι _ i ((sumXEquiv K G φ hφ n).symm (((φ i).f n).hom x)) = x
  rw [sumXEquiv_symm_lof, DirectSum.component.lof_self]

lemma comp_sumProj_ne {i j : ι} (h : i ≠ j) : φ i ≫ sumProj K G φ hφ j = 0 := by
  ext n x
  change DirectSum.component R ι _ j ((sumXEquiv K G φ hφ n).symm (((φ i).f n).hom x)) = 0
  rw [sumXEquiv_symm_lof]
  simp only [DirectSum.component.of, h, ↓reduceDIte]

lemma homologyMap_sumProj_sumHomology (n : ℕ) (j : ι) :
    (HomologicalComplex.homologyMap (sumProj K G φ hφ j) n).hom ∘ₗ sumHomology K G φ n =
      DirectSum.component R ι _ j := by
  refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, sumHomology_lof]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp]
  by_cases h : i = j
  · subst h
    rw [comp_sumProj_self, HomologicalComplex.homologyMap_id, DirectSum.component.lof_self]
    rfl
  · rw [comp_sumProj_ne K G φ hφ h, HomologicalComplex.homologyMap_zero,
      DirectSum.component.of]
    simp only [h, ↓reduceDIte]
    rfl

include hφ in
lemma sumHomology_injective (n : ℕ) : Function.Injective (sumHomology K G φ n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  rw [Submodule.mem_bot]
  refine DFinsupp.ext fun j => ?_
  have := LinearMap.congr_fun (homologyMap_sumProj_sumHomology K G φ hφ n j) w
  simp only [LinearMap.coe_comp, Function.comp_apply, hw, map_zero] at this
  exact this.symm

include hφ in
lemma sumHomology_surjective (n : ℕ) : Function.Surjective (sumHomology K G φ n) := by
  classical
  intro h
  obtain ⟨c, rfl⟩ := homologyπ_surjective' G n h
  set z := (G.iCycles n).hom c
  have hz : (G.d n (n - 1)).hom z = 0 := by
    have := congrArg (fun g => ModuleCat.Hom.hom g c) (G.iCycles_d n (n - 1))
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at this
    exact this
  set w := (sumXEquiv K G φ hφ n).symm z
  have hw : ∀ i, ((K i).d n (n - 1)).hom (w i) = 0 := by
    intro i
    have := congrArg (fun y => y i) (sumXEquiv_symm_d K G φ hφ n (n - 1) z)
    simp only [hz, map_zero, DirectSum.lmap_apply] at this
    exact this.symm
  let ci : ∀ i, (K i).cycles n := fun i =>
    (K i).cyclesMk (w i) (n - 1) (down_next' n) (hw i)
  refine ⟨∑ i ∈ w.support, DirectSum.lof R ι _ i (((K i).homologyπ n).hom (ci i)), ?_⟩
  rw [map_sum]
  simp only [sumHomology_lof]
  have hc : c = ∑ i ∈ w.support, (HomologicalComplex.cyclesMap (φ i) n).hom (ci i) := by
    apply iCycles_injective' G n
    rw [map_sum]
    have h1 : ∀ i, (G.iCycles n).hom ((HomologicalComplex.cyclesMap (φ i) n).hom (ci i)) =
        ((φ i).f n).hom (w i) := by
      intro i
      rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
      congr 1
      exact (K i).i_cyclesMk _ _ _ _
    simp only [h1]
    have h2 : z = sumX K G φ n w := ((sumXEquiv K G φ hφ n).apply_symm_apply z).symm
    change z = _
    rw [h2]
    conv_lhs => rw [← DirectSum.sum_support_of w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← DirectSum.lof_eq_of R, sumX_lof]
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality]

include hφ in
theorem sumHomology_bijective (n : ℕ) : Function.Bijective (sumHomology K G φ n) :=
  ⟨sumHomology_injective K G φ hφ n, sumHomology_surjective K G φ hφ n⟩

/-- **Homology of a degreewise direct sum**: `⨁ i, H_n(K i) ≃ H_n(G)`. -/
noncomputable def sumHomologyEquiv (n : ℕ) :
    (DirectSum ι fun i => (K i).homology n) ≃ₗ[R] G.homology n :=
  LinearEquiv.ofBijective _ (sumHomology_bijective K G φ hφ n)

@[simp]
lemma sumHomologyEquiv_lof (n : ℕ) (i : ι) (x : (K i).homology n) :
    sumHomologyEquiv K G φ hφ n (DirectSum.lof R ι _ i x) =
      (HomologicalComplex.homologyMap (φ i) n).hom x :=
  sumHomology_lof K G φ n i x

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
