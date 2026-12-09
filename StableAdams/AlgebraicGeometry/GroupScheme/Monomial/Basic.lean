module

public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.SplitTorus
public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Extensive.MonoSigmaDesc
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The monomial group scheme `N_n = ∐_{σ ∈ Σ_n} (torus)` and `N_n ⟶ G_n`

Components are the split tori `D(t_1 ⋯ t_n) ⊆ A_n`.  On the component `(σ, t)` the row action is
`(x · (σ, t))_j = t_j x_{σ j}`, i.e. the matrix `M_{ij} = [i = σ j] t_j`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

section algebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The monomial matrix `M_{ij} = [i = σ j] t_j`. -/
def monoMat (σ : Equiv.Perm (Fin n)) (t : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i = σ j then t j else 0

lemma monoMat_mul (σ τ : Equiv.Perm (Fin n)) (t u : Fin n → R) :
    monoMat σ t * monoMat τ u = monoMat (σ * τ) (fun j => t (τ j) * u j) := by
  ext i j
  simp only [monoMat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · by_cases h : i = σ (τ j) <;> simp [h]
  · intro k _ hk
    simp [hk]
  · simp

lemma monoMat_one : monoMat (1 : Equiv.Perm (Fin n)) (fun _ => (1 : R)) = 1 := by
  ext i j
  simp only [monoMat, Matrix.of_apply, Matrix.one_apply, Equiv.Perm.one_apply]
  by_cases h : i = j <;> simp [h]

lemma vecMul_monoMat (σ : Equiv.Perm (Fin n)) (t x : Fin n → R) :
    Matrix.vecMul x (monoMat σ t) = fun j => t j * x (σ j) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, monoMat, Matrix.of_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [mul_comm]

/-- The monomial element `(σ, t)` of `GL_n`, with inverse `(σ⁻¹, (t_{σ⁻¹ j}⁻¹)_j)`. -/
def monoGL (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) : GL (Fin n) R where
  val := monoMat σ fun j => (t j : R)
  inv := monoMat σ⁻¹ fun j => ((t (σ⁻¹ j))⁻¹ : Rˣ)
  val_inv := by
    rw [monoMat_mul, mul_inv_cancel]
    convert monoMat_one using 2
    funext j
    simp
  inv_val := by
    rw [monoMat_mul, inv_mul_cancel]
    convert monoMat_one using 2
    funext j
    simp

lemma monoGL_mul (σ τ : Equiv.Perm (Fin n)) (t u : Fin n → Rˣ) :
    monoGL σ t * monoGL τ u = monoGL (σ * τ) (fun j => t (τ j) * u j) :=
  Units.ext (by simp [monoGL, monoMat_mul])

lemma monoGL_one : monoGL (1 : Equiv.Perm (Fin n)) (fun _ => (1 : Rˣ)) = 1 :=
  Units.ext (by simp [monoGL, monoMat_one])

lemma monoGL_map {S : Type*} [CommRing S] (f : R →+* S) (σ : Equiv.Perm (Fin n))
    (t : Fin n → Rˣ) :
    Matrix.GeneralLinearGroup.map f (monoGL σ t) =
      monoGL σ (fun j => Units.map f.toMonoidHom (t j)) := by
  apply Units.ext
  ext i j
  change f (monoMat σ (fun j => (t j : R)) i j) = monoMat σ _ i j
  simp only [monoMat, Matrix.of_apply]
  split_ifs <;> simp

/-- Monomial matrices determine their permutation and torus coordinates; distinct permutations
give distinct matrices unless the ring is trivial. -/
lemma monoGL_eq_iff [Nontrivial R] (σ τ : Equiv.Perm (Fin n)) (t u : Fin n → Rˣ) :
    monoGL σ t = monoGL τ u ↔ σ = τ ∧ t = u := by
  constructor
  · intro h
    have hentry : ∀ j, (t j : R) = if σ j = τ j then (u j : R) else 0 := by
      intro j
      have := congrArg (fun M : GL (Fin n) R => (M : Matrix (Fin n) (Fin n) R) (σ j) j) h
      simpa [monoGL, monoMat] using this
    have hστ : σ = τ := by
      ext j
      by_contra hne
      have := hentry j
      have hne' : ¬ σ j = τ j := fun e => hne (congrArg Fin.val e)
      simp only [hne', ↓reduceIte] at this
      exact (t j).ne_zero this
    subst hστ
    refine ⟨rfl, funext fun j => Units.ext ?_⟩
    simpa using hentry j
  · rintro ⟨rfl, rfl⟩; rfl

end algebra

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

lemma monoGL_injective {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (monoGL (R := R) σ) := by
  intro t u h
  funext j
  apply Units.ext
  have := congrArg (fun M : GL (Fin n) R => (M : Matrix (Fin n) (Fin n) R) (σ j) j) h
  simpa [monoGL, monoMat] using this

variable (B : Scheme.{0}) (n : ℕ)

/-- `N_n = ∐_{σ ∈ Σ_n}` (torus), as a scheme. -/
noncomputable abbrev NSch : Scheme.{0} := ∐ fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})

/-- The structure map of `N_n`. -/
noncomputable def NStr : NSch B n ⟶ B := Sigma.desc fun _ => torStr B n

/-- `N_n` over `B`. -/
noncomputable abbrev NOver : Over B := Over.mk (NStr B n)

variable {B n}

/-- The component inclusion of `σ`. -/
noncomputable def NιOver (σ : Equiv.Perm (Fin n)) : TorOver B n ⟶ NOver B n :=
  Over.homMk (Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ)
    (by change _ ≫ NStr B n = _; rw [NStr, Sigma.ι_desc]; rfl)

/-- The monomial component `T_n ⟶ G_n`, `t ↦ M_σ(t)`. -/
noncomputable def monoComp (σ : Equiv.Perm (Fin n)) : TorOver B n ⟶ GLn B n :=
  (glEquiv _).symm (monoGL σ (torEquiv _ (𝟙 _)))

lemma monoComp_points {T : Over B} (σ : Equiv.Perm (Fin n)) (φ : T ⟶ TorOver B n) :
    glEquiv T (φ ≫ monoComp σ) = monoGL σ (torEquiv T φ) := by
  rw [monoComp, glEquiv_comp, Equiv.apply_symm_apply, monoGL_map]
  congr 1
  conv_rhs => rw [← Category.comp_id φ, torEquiv_comp]

/-- The monomial-matrix morphism `N_n ⟶ G_n`. -/
noncomputable def monoInc : NOver B n ⟶ GLn B n :=
  Over.homMk (Sigma.desc fun σ => (monoComp σ).left) (by
    apply Sigma.hom_ext
    intro σ
    change Sigma.ι _ σ ≫ (Sigma.desc fun σ => (monoComp σ).left) ≫ glStr B n =
      Sigma.ι _ σ ≫ NStr B n
    rw [← Category.assoc, Sigma.ι_desc, NStr, Sigma.ι_desc]
    exact Over.w (monoComp σ))

lemma NιOver_monoInc (σ : Equiv.Perm (Fin n)) : NιOver σ ≫ monoInc = monoComp (B := B) σ := by
  ext1
  exact Sigma.ι_desc _ _

/-- Turning a scheme map into the torus into a `B`-point. -/
noncomputable def torPt {T : Scheme.{0}} (a : T ⟶ (torOpens B n : Scheme.{0})) :
    Over.mk (a ≫ torStr B n) ⟶ TorOver B n :=
  Over.homMk a rfl

lemma monoComp_left_eq {T : Scheme.{0}} {σ τ : Equiv.Perm (Fin n)}
    (a b : T ⟶ (torOpens B n : Scheme.{0})) (h : a ≫ (monoComp σ).left = b ≫ (monoComp τ).left) :
    monoGL σ (torEquiv _ (torPt a)) = monoGL τ (torEquiv _ (Over.homMk b (by
      have := congrArg (· ≫ glStr B n) h
      simp only [Category.assoc] at this
      have hσ := Over.w (monoComp (B := B) σ)
      have hτ := Over.w (monoComp (B := B) τ)
      simp only [GLn, TorOver, Over.mk_hom] at hσ hτ
      rw [hσ, hτ] at this
      exact this.symm) : Over.mk (a ≫ torStr B n) ⟶ TorOver B n)) := by
  rw [← monoComp_points, ← monoComp_points]
  congr 1
  ext1
  exact h

instance (σ : Equiv.Perm (Fin n)) : Mono (monoComp (B := B) σ).left := by
  constructor
  intro T a b h
  have := monoComp_left_eq a b h
  have := monoGL_injective σ this
  have := (torEquiv _).injective this
  exact congrArg Over.Hom.left this

/-- The monomial morphism `N_n ⟶ G_n` is a
monomorphism. -/
instance mono_monoInc_left : Mono (monoInc (B := B) (n := n)).left := by
  change Mono (Sigma.desc fun σ => (monoComp (B := B) σ).left)
  apply mono_sigmaDesc
  intro σ τ hστ T a b h
  have heq := monoComp_left_eq a b h
  by_cases hT : Nonempty T
  · exfalso
    have : Nonempty (⊤ : T.Opens) := ⟨⟨hT.some, trivial⟩⟩
    exact hστ ((monoGL_eq_iff σ τ _ _).mp heq).1
  · rw [not_nonempty_iff] at hT
    exact ⟨isInitialOfIsEmpty⟩

instance : Mono (monoInc (B := B) (n := n)) :=
  (Over.forget B).mono_of_mono_map (mono_monoInc_left)

end StableAdams.AlgebraicPermutativeCategories
