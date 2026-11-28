module

public import StableAdams.RingTheory.MvPolynomial.Symmetric.VanishingOnHyperplane
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.MatrixTorusWeylInvariants
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.NormalizerCohomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Gradings and restrictions on the torus side

* `IsDeg K k y`: `y ∈ ⨁ H^{2j}(K)` is concentrated in degree `k`.  Under
  `torusUCohomologyAlgEquiv`, homogeneous polynomials of degree `k` correspond to classes
  concentrated in degree `k` (`isDeg_TU_of_isHomogeneous`, `isHomogeneous_of_isDeg`).
* The block embedding `T_κ → T_ι` restricts `z_i ↦ z_i` (`i ≠ i₀`) and `z_{i₀} ↦ 0`, i.e. it is
  `resPoly i₀` on polynomials (`torusRes_eq`).
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace StableAdams.ConnectiveComplexKTheory

/-! ### Concentration in one degree -/

/-- `y` is concentrated in degree `k`. -/
def IsDeg (K : SSet.{0}) (k : ℕ) (y : EvenCoh K) : Prop := ∃ a, y = evOf K k a

variable {K L : SSet.{0}}

theorem IsDeg.zero (k : ℕ) : IsDeg K k 0 := ⟨0, (map_zero _).symm⟩

theorem IsDeg.add {k : ℕ} {y z : EvenCoh K} (hy : IsDeg K k y) (hz : IsDeg K k z) :
    IsDeg K k (y + z) := by
  obtain ⟨a, rfl⟩ := hy; obtain ⟨b, rfl⟩ := hz
  exact ⟨a + b, (map_add _ _ _).symm⟩

theorem IsDeg.smul {k : ℕ} (c : ℚ) {y : EvenCoh K} (hy : IsDeg K k y) : IsDeg K k (c • y) := by
  obtain ⟨a, rfl⟩ := hy
  exact ⟨c • a, (DirectSum.of_smul _ _ _ _).symm⟩

theorem IsDeg.mul {i j : ℕ} {y z : EvenCoh K} (hy : IsDeg K i y) (hz : IsDeg K j z) :
    IsDeg K (i + j) (y * z) := by
  obtain ⟨a, rfl⟩ := hy; obtain ⟨b, rfl⟩ := hz
  exact ⟨_, evOf_cupQ' (by ring) (by ring) a b⟩

theorem IsDeg.one : IsDeg K 0 1 := ⟨oneQ K, rfl⟩

theorem IsDeg.pow {i : ℕ} {y : EvenCoh K} (hy : IsDeg K i y) (n : ℕ) : IsDeg K (i * n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact IsDeg.one
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hy

theorem IsDeg.prod {α : Type} (s : Finset α) (f : α → EvenCoh K) (d : α → ℕ)
    (h : ∀ a ∈ s, IsDeg K (d a) (f a)) : IsDeg K (∑ a ∈ s, d a) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsDeg.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem IsDeg.sum {α : Type} (s : Finset α) (f : α → EvenCoh K) {k : ℕ}
    (h : ∀ a ∈ s, IsDeg K k (f a)) : IsDeg K k (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsDeg.zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem IsDeg.apply_ne {k j : ℕ} {y : EvenCoh K} (hy : IsDeg K k y) (h : j ≠ k) : y j = 0 := by
  obtain ⟨a, rfl⟩ := hy
  exact DirectSum.of_eq_of_ne _ _ _ (fun h' => h h')

theorem IsDeg.eq_evOf {k : ℕ} {y : EvenCoh K} (hy : IsDeg K k y) : y = evOf K k (y k) := by
  obtain ⟨a, rfl⟩ := hy
  rw [DirectSum.of_eq_same]

theorem isDeg_evMap (f : K ⟶ L) {k : ℕ} {y : EvenCoh L} (hy : IsDeg L k y) :
    IsDeg K k (evMap f y) := by
  obtain ⟨a, rfl⟩ := hy
  exact ⟨_, evMap_evOf f k a⟩

/-- Pull-back is functorial. -/
theorem evMap_comp (f : K ⟶ L) {M : SSet.{0}} (g : L ⟶ M) (x : EvenCoh M) :
    evMap (f ≫ g) x = evMap f (evMap g x) := by
  refine DFinsupp.ext fun k => ?_
  rw [evMap_apply_component, evMap_apply_component, evMap_apply_component, HQmap_comp]
  rfl

/-! ### The torus -/

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The polynomial description of the torus bar. -/
abbrev TU : MvPolynomial ι ℚ ≃ₐ[ℚ] EvenCoh (singBar (torusU ι)) := torusUCohomologyAlgEquiv ι

variable {ι}

theorem isDeg_TU_X (i : ι) : IsDeg _ 1 (TU ι (X i)) := ⟨zU ι i, torusUCohomologyAlgEquiv_X ι i⟩

theorem isDeg_TU_C (c : ℚ) : IsDeg _ 0 (TU ι (C c)) := by
  rw [show (C c : MvPolynomial ι ℚ) = c • 1 by rw [smul_eq_C_mul, mul_one], map_smul, map_one]
  exact IsDeg.one.smul c

theorem isDeg_TU_monomial (d : ι →₀ ℕ) (c : ℚ) :
    IsDeg _ d.degree (TU ι (MvPolynomial.monomial d c)) := by
  rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod]
  have h := (isDeg_TU_C (ι := ι) c).mul (IsDeg.prod Finset.univ (fun i => TU ι (X i ^ d i))
    (fun i => d i) fun i _ => by rw [map_pow]; simpa using (isDeg_TU_X i).pow (d i))
  rw [zero_add, ← degree_eq_sum] at h
  exact h

theorem isDeg_TU_of_isHomogeneous {f : MvPolynomial ι ℚ} {k : ℕ} (hf : f.IsHomogeneous k) :
    IsDeg _ k (TU ι f) := by
  rw [f.as_sum, map_sum]
  refine IsDeg.sum _ _ fun d hd => ?_
  have hdeg := hf (mem_support_iff.1 hd)
  have hw : (Finsupp.weight 1) d = (Finsupp.weight fun _ : ι => (1 : ℕ)) d := rfl
  rw [hw, ← Finsupp.degree_eq_weight_one] at hdeg
  rw [← hdeg]
  exact isDeg_TU_monomial d _

theorem isHomogeneous_of_isDeg {f : MvPolynomial ι ℚ} {k : ℕ} (hf : IsDeg _ k (TU ι f)) :
    f.IsHomogeneous k := by
  have hcomp : ∀ j, j ≠ k → homogeneousComponent j f = 0 := by
    intro j hj
    apply (TU ι).injective
    rw [map_zero]
    have hj' := isDeg_TU_of_isHomogeneous (homogeneousComponent_isHomogeneous j f)
    rw [hj'.eq_evOf]
    have : (TU ι (homogeneousComponent j f)) j = (TU ι f) j := by
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      rw [DFinsupp.finsetSum_apply]
      by_cases hjr : j ∈ Finset.range (f.totalDegree + 1)
      · rw [Finset.sum_eq_single j (fun b _ hb =>
          (isDeg_TU_of_isHomogeneous (homogeneousComponent_isHomogeneous b f)).apply_ne
            (Ne.symm hb)) (fun h => absurd hjr h)]
      · rw [Finset.sum_eq_zero fun b hb =>
          (isDeg_TU_of_isHomogeneous (homogeneousComponent_isHomogeneous b f)).apply_ne
            (fun (h : j = b) => hjr (h ▸ hb))]
        rw [homogeneousComponent_eq_zero j f (by simp at hjr; omega), map_zero]
        rfl
    rw [this, hf.apply_ne hj]
    exact map_zero _
  rw [← sum_homogeneousComponent f]
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  by_cases hj : j = k
  · subst hj; exact homogeneousComponent_isHomogeneous j f
  · rw [hcomp j hj]; exact isHomogeneous_zero _ _ _

/-! ### Trivial homomorphisms -/

/-- A trivial homomorphism kills positive-degree cohomology. -/
theorem HQmap_singBarMap_one {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SequentialSpace A] [T2Space A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [SequentialSpace B] [T2Space B] {n : ℕ} (hn : n ≠ 0) (α : HQ (singBar B) n) :
    HQmap (singBarMap (1 : A →* B) continuous_one_hom) n α = 0 := by
  have h : (1 : A →* B) = (1 : TorusN 0 →* B).comp (1 : A →* TorusN 0) := by ext; rfl
  rw [singBarMap_congr h _ ((continuous_one_hom (A := TorusN 0) (B := B)).comp
      (continuous_one_hom (A := A) (B := TorusN 0))),
    singBarMap_comp _ continuous_one_hom _ continuous_one_hom, HQmap_comp,
    ConcreteCategory.comp_apply, HQ_PT_eq_zero hn (HQmap _ n α), map_zero]

/-! ### The block embedding of tori -/

variable (i₀ : ι)

/-- Restriction along `T_κ → T_ι` on even cohomology. -/
abbrev torusRes : EvenCoh (singBar (torusU ι)) →+* EvenCoh (singBar (torusU (Kap i₀))) :=
  evMap (singBarMap (extT i₀) (continuous_extT i₀))

theorem torusChar_extT_ne (i : ι) (h : i ≠ i₀) :
    (torusChar i).comp (extT i₀) = torusChar (⟨i, h⟩ : Kap i₀) := by
  ext t
  change extMat i₀ (((t : UG (Kap i₀)) : Matrix _ _ ℂ)) i i = _
  exact extMat_apply_kap (i₀ := i₀) _ ⟨i, h⟩ ⟨i, h⟩

theorem torusChar_extT_self : (torusChar i₀).comp (extT i₀) = 1 := by
  ext t
  change extMat i₀ (((t : UG (Kap i₀)) : Matrix _ _ ℂ)) i₀ i₀ = 1
  rw [extMat_row, ite_eq_left rfl]

theorem torusRes_zU_ne (i : ι) (h : i ≠ i₀) :
    HQmap (singBarMap (extT i₀) (continuous_extT i₀)) 2 (zU ι i) = zU (Kap i₀) ⟨i, h⟩ := by
  rw [zU, zU, ← ConcreteCategory.comp_apply, ← HQmap_comp, ← singBarMap_comp,
    singBarMap_congr (torusChar_extT_ne i₀ i h) _ (continuous_torusChar _)]

theorem torusRes_zU_self :
    HQmap (singBarMap (extT i₀) (continuous_extT i₀)) 2 (zU ι i₀) = 0 := by
  rw [zU, ← ConcreteCategory.comp_apply, ← HQmap_comp, ← singBarMap_comp,
    singBarMap_congr (torusChar_extT_self i₀) _ continuous_one_hom]
  exact HQmap_singBarMap_one two_ne_zero _

/-- **The restriction to `T_κ` is `X_{i₀} ↦ 0` on polynomials.** -/
theorem torusRes_eq (f : MvPolynomial ι ℚ) :
    torusRes i₀ (TU ι f) = TU (Kap i₀) (resPoly i₀ f) := by
  have h : (torusRes i₀).toRatAlgHom.comp (TU ι).toAlgHom =
      (TU (Kap i₀)).toAlgHom.comp (resPoly i₀) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply]
    change torusRes i₀ (TU ι (X i)) = TU (Kap i₀) (resPoly i₀ (X i))
    rw [torusUCohomologyAlgEquiv_X, evMap_evOf]
    by_cases hi : i = i₀
    · subst hi
      rw [resPoly_X_self, map_zero]
      change evOf _ 1 (HQmap _ 2 (zU ι i)) = 0
      rw [torusRes_zU_self]
      exact map_zero _
    · rw [resPoly_X_ne i hi, torusUCohomologyAlgEquiv_X]
      change evOf _ 1 (HQmap _ 2 (zU ι i)) = _
      rw [torusRes_zU_ne i₀ i hi]
  exact congrArg (fun φ => φ f) h

end StableAdams.ConnectiveComplexKTheory
