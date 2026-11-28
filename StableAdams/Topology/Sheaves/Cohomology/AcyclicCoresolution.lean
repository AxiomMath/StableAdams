module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Acyclic coresolutions compute `Ext` in the second variable

Let `C` be abelian with `Ext` groups, `A F : C`, `R : CochainComplex C ℕ`
and `η : F ⟶ R⁰` with `0 ⟶ F ⟶ R⁰ ⟶ R¹` and every `Rⁿ ⟶ R^{n+1} ⟶ R^{n+2}` exact and `η` mono. If every `Rᵖ` is
`Ext(A, -)`-acyclic, then `Ext^n(A, F) ≃+ Hⁿ(Hom(A, R^•))` (e.g. sheaf cohomology `Ext^n(ℤ_U, F)` by sections of a
flasque resolution).

* `stage`, `Zs`, `ιs`, `πs`, `ses`, `exact_stage`, `ses_shortExact`: the cosyzygies `Z⁰ = F`,
  `Z^{n+1} = coker(Zⁿ ⟶ Rⁿ)` and the short exact sequences `0 ⟶ Zⁿ ⟶ Rⁿ ⟶ Z^{n+1} ⟶ 0`;
* `comp_extClass_bijective`, `comp_extClass_surjective_zero`, `comp_extClass_zero_eq_zero_iff`: covariant
  dimension shifting;
* `cocyc`, `cobound`, `cohH`: the cohomology of `Hom(A, R^•)`;
* **`cohEquivExtSucc`**, **`cohEquivExtZero`**.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Abelian

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace CoResolution

section dimshift

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (A : C) {S : ShortComplex C}
  (hS : S.ShortExact)

include hS

/-- **Covariant dimension shift**: `δ : Ext^{q+1}(A, X₃) ⟶ Ext^{q+2}(A, X₁)` is bijective if `X₂` is acyclic. -/
theorem comp_extClass_bijective (q : ℕ) (h₁ : ∀ x : Ext A S.X₂ (q + 1), x = 0)
    (h₂ : ∀ x : Ext A S.X₂ (q + 2), x = 0) :
    Function.Bijective (hS.extClass.postcomp A (show q + 1 + 1 = q + 2 by omega)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ A hS x (show q + 1 + 1 = q + 2 by omega) hx
    rw [h₁ x₂, Ext.zero_comp] at hx₂
    exact hx₂.symm
  · obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ A hS y (h₂ _) (show q + 1 + 1 = q + 2 by omega)
    exact ⟨x₃, hx₃⟩

/-- In degree zero, `δ : Hom(A, X₃) ⟶ Ext¹(A, X₁)` is surjective if `Ext¹(A, X₂) = 0`. -/
theorem comp_extClass_surjective_zero (h₁ : ∀ x : Ext A S.X₂ 1, x = 0) :
    Function.Surjective (fun x : Ext A S.X₃ 0 => x.comp hS.extClass (show 0 + 1 = 1 by omega)) := fun y => by
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ A hS y (h₁ _) (show 0 + 1 = 1 by omega)
  exact ⟨x₃, hx₃⟩

/-- Its kernel consists of the compositions with `X₂ ⟶ X₃`. -/
theorem comp_extClass_zero_eq_zero_iff (x : Ext A S.X₃ 0) :
    x.comp hS.extClass (show 0 + 1 = 1 by omega) = 0 ↔ ∃ y : Ext A S.X₂ 0, y.comp (Ext.mk₀ S.g) (add_zero 0) = x := by
  constructor
  · intro h; exact Ext.covariant_sequence_exact₃ A hS x (show 0 + 1 = 1 by omega) h
  · rintro ⟨y, rfl⟩
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

end dimshift

variable {C : Type u} [Category.{v} C] [Abelian C] (R : CochainComplex C ℕ) {F : C} (η : F ⟶ R.X 0)
  (wη : η ≫ R.d 0 1 = 0)

/-- **The cosyzygies of the coresolution**, with the induced maps into `R`. -/
def stage : (n : ℕ) → {p : (Z : C) × (Z ⟶ R.X n) // p.2 ≫ R.d n (n + 1) = 0}
  | 0 => ⟨⟨F, η⟩, wη⟩
  | n + 1 => ⟨⟨cokernel (stage n).1.2, cokernel.desc (stage n).1.2 (R.d n (n + 1)) (stage n).2⟩, by
      rw [← cancel_epi (cokernel.π _), ← Category.assoc, cokernel.π_desc, HomologicalComplex.d_comp_d,
        comp_zero]⟩

/-- The cosyzygy `Zⁿ`. -/
abbrev Zs (n : ℕ) : C := (stage R η wη n).1.1

/-- The inclusion `ιs n : Zⁿ ⟶ Rⁿ`. -/
abbrev ιs (n : ℕ) : Zs R η wη n ⟶ R.X n := (stage R η wη n).1.2

/-- The projection `πs n : Rⁿ ⟶ Z^{n+1}`. -/
abbrev πs (n : ℕ) : R.X n ⟶ Zs R η wη (n + 1) := cokernel.π (ιs R η wη n)

lemma ι_d (n : ℕ) : ιs R η wη n ≫ R.d n (n + 1) = 0 := (stage R η wη n).2

lemma π_ι (n : ℕ) : πs R η wη n ≫ ιs R η wη (n + 1) = R.d n (n + 1) :=
  cokernel.π_desc _ _ _

/-- **The short exact sequence** `0 ⟶ Zⁿ ⟶ Rⁿ ⟶ Z^{n+1} ⟶ 0`. -/
abbrev ses (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (ιs R η wη n) (πs R η wη n) (cokernel.condition _)

variable {R η wη}

/-- Exactness of `Zⁿ ⟶ Rⁿ ⟶ R^{n+1}`. -/
theorem exact_stage (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
    (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact) :
    ∀ n, (ShortComplex.mk (ιs R η wη n) (R.d n (n + 1)) (ι_d R η wη n)).Exact
  | 0 => hex₀
  | n + 1 => by
    let φ : ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2)) (HomologicalComplex.d_comp_d _ _ _ _) ⟶
        ShortComplex.mk (ιs R η wη (n + 1)) (R.d (n + 1) (n + 2)) (ι_d R η wη (n + 1)) :=
      { τ₁ := πs R η wη n
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by simp [π_ι]
        comm₂₃ := by simp }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π _))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (hex n)

/-- **The cosyzygy sequences are short exact.** -/
theorem ses_shortExact (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
    (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact) (n : ℕ) : (ses R η wη n).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) ?_
    (inferInstanceAs (Epi (cokernel.π _)))
  cases n with
  | zero => exact hη
  | succ n => exact (exact_stage hex₀ hex n).mono_cokernelDesc

section shift

variable [HasExt.{w} C] (A : C)
  (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hacyc : ∀ p q, ∀ x : Ext A (R.X p) (q + 1), x = 0)

include hη hex₀ hex hacyc

/-- One dimension shift: `Ext^{q+1}(A, Z^{k+1}) ≃+ Ext^{q+2}(A, Z^k)`. -/
def shiftOne (k q : ℕ) : Ext A (Zs R η wη (k + 1)) (q + 1) ≃+ Ext A (Zs R η wη k) (q + 2) :=
  AddEquiv.ofBijective ((ses_shortExact hη hex₀ hex k).extClass.postcomp A (show q + 1 + 1 = q + 2 by omega))
    (comp_extClass_bijective A (ses_shortExact hη hex₀ hex k) q (hacyc k q) (hacyc k (q + 1)))

/-- **Iterated dimension shifting**: `Ext^{n+1}(A, Z^k) ≃+ Ext^1(A, Z^{k+n})`. -/
def extShift : (n k : ℕ) → Ext A (Zs R η wη k) (n + 1) ≃+ Ext A (Zs R η wη (k + n)) 1
  | 0, k => AddEquiv.refl _
  | n + 1, k =>
    (shiftOne A hη hex₀ hex hacyc k n).symm.trans
      ((extShift n (k + 1)).trans (by rw [show k + 1 + n = k + (n + 1) by omega]))

end shift

/-! ### Cocycles and coboundaries of `Hom(A, R^•)` -/

section coh

variable (R) (A : C)

/-- Cocycles of `Hom(A, R^•)` in degree `m`. -/
def cocyc (m : ℕ) : AddSubgroup (A ⟶ R.X m) := (Preadditive.rightComp A (R.d m (m + 1))).ker

/-- Coboundaries of `Hom(A, R^•)` in degree `m + 1`. -/
def cobound (m : ℕ) : AddSubgroup (A ⟶ R.X (m + 1)) := (Preadditive.rightComp A (R.d m (m + 1))).range

/-- **The cohomology of `Hom(A, R^•)`**: `H⁰ = Z⁰`, `H^{n+1} = Z^{n+1} / B^{n+1}`. -/
def cohH : ℕ → Type v
  | 0 => cocyc R A 0
  | n + 1 => cocyc R A (n + 1) ⧸ (cobound R A n).addSubgroupOf (cocyc R A (n + 1))

instance : (n : ℕ) → AddCommGroup (cohH R A n)
  | 0 => inferInstanceAs (AddCommGroup (cocyc R A 0))
  | n + 1 => inferInstanceAs (AddCommGroup (cocyc R A (n + 1) ⧸ _))

variable {R} (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

include hη hex₀ hex

lemma mono_ιs (m : ℕ) : Mono (ιs R η wη m) := (ses_shortExact hη hex₀ hex m).mono_f

/-- `ψ ↦ ψ ≫ ιs` as a map into cocycles. -/
def cocycHom (m : ℕ) : (A ⟶ Zs R η wη m) →+ cocyc R A m where
  toFun ψ := ⟨ψ ≫ ιs R η wη m, by
    change (ψ ≫ ιs R η wη m) ≫ R.d m (m + 1) = 0
    rw [Category.assoc, ι_d, comp_zero]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- **Cocycles are maps into the cosyzygy**: `(A ⟶ Z^m) ≃+ Z^m(Hom(A, R))`. -/
def cocycEquiv (m : ℕ) : (A ⟶ Zs R η wη m) ≃+ cocyc R A m :=
  AddEquiv.ofBijective (cocycHom A m)
    ⟨fun ψ ψ' h => by
      have := mono_ιs hη hex₀ hex m
      exact (cancel_mono (ιs R η wη m)).1 (congrArg Subtype.val h),
     fun φ => by
      have := mono_ιs hη hex₀ hex m
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (exact_stage hex₀ hex m).fIsKernel φ.1 φ.2
      exact ⟨l, Subtype.ext hl⟩⟩

lemma cocycEquiv_apply (m : ℕ) (ψ : A ⟶ Zs R η wη m) :
    (cocycEquiv A hη hex₀ hex m ψ).1 = ψ ≫ ιs R η wη m := rfl

/-- Coboundaries correspond to compositions with `πs n : Rⁿ ⟶ Z^{n+1}`. -/
lemma map_range_π (n : ℕ) :
    ((Preadditive.rightComp A (πs R η wη n)).range).map (cocycEquiv A hη hex₀ hex (n + 1)).toAddMonoidHom =
      (cobound R A n).addSubgroupOf (cocyc R A (n + 1)) := by
  ext ⟨φ, hφ⟩
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddSubgroup.mem_addSubgroupOf, cobound]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, h⟩
    refine ⟨g, ?_⟩
    have := congrArg Subtype.val h
    change (g ≫ πs R η wη n) ≫ ιs R η wη (n + 1) = φ at this
    change g ≫ R.d n (n + 1) = φ
    rw [← this, Category.assoc, π_ι]
  · rintro ⟨g, hg⟩
    change g ≫ R.d n (n + 1) = φ at hg
    refine ⟨g ≫ πs R η wη n, ⟨g, rfl⟩, Subtype.ext ?_⟩
    change (g ≫ πs R η wη n) ≫ ιs R η wη (n + 1) = φ
    rw [Category.assoc, π_ι, hg]

variable [HasExt.{w} C]

/-- The degree-zero connecting map, as a map out of `Hom`. -/
def δ₀ (n : ℕ) : (A ⟶ Zs R η wη (n + 1)) →+ Ext A (Zs R η wη n) 1 where
  toFun x := (Ext.mk₀ x).comp (ses_shortExact hη hex₀ hex n).extClass (show 0 + 1 = 1 by omega)
  map_zero' := by simp
  map_add' x y := by rw [Ext.mk₀_add, Ext.add_comp]

lemma δ₀_surjective (hacyc : ∀ p q, ∀ x : Ext A (R.X p) (q + 1), x = 0) (n : ℕ) :
    Function.Surjective (δ₀ A hη hex₀ hex n) := by
  intro z
  obtain ⟨x, hx⟩ := comp_extClass_surjective_zero A (ses_shortExact hη hex₀ hex n) (hacyc n 0) z
  refine ⟨Ext.addEquiv₀ x, ?_⟩
  show (Ext.mk₀ (Ext.addEquiv₀ x)).comp (ses_shortExact hη hex₀ hex n).extClass (show 0 + 1 = 1 by omega) = z
  rw [Ext.mk₀_addEquiv₀_apply]
  exact hx

lemma ker_δ₀ (n : ℕ) : (δ₀ A hη hex₀ hex n).ker = (Preadditive.rightComp A (πs R η wη n)).range := by
  ext ψ
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  change (Ext.mk₀ ψ).comp (ses_shortExact hη hex₀ hex n).extClass (show 0 + 1 = 1 by omega) = 0 ↔ _
  rw [comp_extClass_zero_eq_zero_iff A (ses_shortExact hη hex₀ hex n)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Ext.addEquiv₀ y, ?_⟩
    change Ext.addEquiv₀ y ≫ πs R η wη n = ψ
    apply (Ext.mk₀_bijective A _).1
    rw [← hy, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
  · rintro ⟨g, hg⟩
    change g ≫ πs R η wη n = ψ at hg
    subst hg
    exact ⟨Ext.mk₀ g, by rw [Ext.mk₀_comp_mk₀]⟩

/-- **`H^{n+1}(Hom(A, R)) ≃+ Ext¹(A, Zⁿ)`.** -/
def cohSuccEquivExtOne (hacyc : ∀ p q, ∀ x : Ext A (R.X p) (q + 1), x = 0) (n : ℕ) :
    cohH R A (n + 1) ≃+ Ext A (Zs R η wη n) 1 :=
  (QuotientAddGroup.congr _ _ (cocycEquiv A hη hex₀ hex (n + 1)).symm (by
      rw [← map_range_π A hη hex₀ hex n, AddSubgroup.map_map]
      convert AddSubgroup.map_id _
      ext; simp)).trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_δ₀ A hη hex₀ hex n).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (δ₀_surjective A hη hex₀ hex hacyc n)))

/-- **Acyclic coresolutions compute `Ext`**: `H^{n+1}(Hom(A, R)) ≃+ Ext^{n+1}(A, F)`. -/
def cohEquivExtSucc (hacyc : ∀ p q, ∀ x : Ext A (R.X p) (q + 1), x = 0) (n : ℕ) :
    cohH R A (n + 1) ≃+ Ext A F (n + 1) :=
  (cohSuccEquivExtOne A hη hex₀ hex hacyc n).trans
    ((by rw [Nat.zero_add] : Ext A (Zs R η wη n) 1 ≃+ Ext A (Zs R η wη (0 + n)) 1).trans
      (extShift A hη hex₀ hex hacyc n 0).symm)

/-- **Degree zero**: `H⁰(Hom(A, R)) ≃+ Ext⁰(A, F)`. -/
def cohEquivExtZero : cohH R A 0 ≃+ Ext A F 0 :=
  (cocycEquiv A hη hex₀ hex 0).symm.trans Ext.addEquiv₀.symm

end coh

end CoResolution

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
