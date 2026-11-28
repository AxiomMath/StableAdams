module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivialization of a Kan fibration over a standard simplex: the maps

For a Kan fibration `p : P ⟶ Δ[a]` with fibre `F` over the vertex `0`, we construct
* the contraction `contractZero a : Δ[a] ⊗ Δ[1] ⟶ Δ[a]`, `(j, 0) ↦ 0`, `(j, 1) ↦ j`;
* the lift `H : P ⊗ Δ[1] ⟶ P` of `(e, t) ↦ h(p e, t)` ending at the identity and constant on
  `F ⊗ Δ[1]`, and the retraction `r = H(-, 0) : P ⟶ F` with `r|_F = 𝟙`;
* the lift `K : (F ⊗ Δ[a]) ⊗ Δ[1] ⟶ P` of `h(x, t)` starting at `f` and constant over `x = 0`;
* the maps over `Δ[a]`: `incl = K(-, 1) : F ⊗ Δ[a] ⟶ P` and `rp = (r, p) : P ⟶ F ⊗ Δ[a]`;
* the homotopy over `Δ[a]` from `𝟙 (F ⊗ Δ[a])` to `incl ≫ rp`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-! ### The contraction of `Δ[a]` onto the vertex `0` -/

/-- `(x, s) ↦ (k ↦ if s k = 0 then 0 else x k)`. -/
def contractZeroHom {m d : ℕ} (x : Fin (d + 1) →o Fin (m + 1)) (s : Fin (d + 1) →o Fin 2) :
    Fin (d + 1) →o Fin (m + 1) :=
  ⟨fun k => if s k = 0 then 0 else x k, by
    intro a b hab
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso
      have := s.monotone hab
      rw [h2] at this
      exact h1 (Fin.le_zero_iff.1 this)
    · exact x.monotone hab⟩

/-- The vertex `0` of `Δ[a]`. -/
abbrev v0 (a : ℕ) : (Δ[a] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The contraction `h : Δ[a] ⊗ Δ[1] ⟶ Δ[a]` from the constant map at `0` to the identity:
the monotone map `[a] × [1] → [a]`, `(j, 0) ↦ 0`, `(j, 1) ↦ j`. -/
def contractZero (a : ℕ) : Δ[a] ⊗ Δ[1] ⟶ (Δ[a] : SSet.{u}) where
  app _ := TypeCat.ofHom fun z =>
    stdSimplex.objMk (contractZeroHom (stdSimplex.asOrderHom z.1) (stdSimplex.asOrderHom z.2))
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma ι₀_contractZero (a : ℕ) : ι₀ ≫ contractZero.{u} a = SSet.const (v0 a) := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro k
  change (if (0 : Fin 2) = 0 then 0 else x k) = 0
  exact ite_eq_left rfl

@[reassoc (attr := simp)]
lemma ι₁_contractZero (a : ℕ) : ι₁ ≫ contractZero.{u} a = 𝟙 _ := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro k
  change (if (1 : Fin 2) = 0 then 0 else x k) = x k
  exact ite_eq_right (by decide)

@[reassoc (attr := simp)]
lemma const_whiskerRight_contractZero (X : SSet.{u}) (a : ℕ) :
    (SSet.const (v0 a) : X ⟶ Δ[a]) ▷ Δ[1] ≫ contractZero.{u} a = SSet.const (v0 a) := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro k
  change (if _ then 0 else (0 : Fin (a + 1))) = 0
  split_ifs <;> rfl

/-! ### The setting -/

variable {P : SSet.{u}} {a : ℕ} (p : P ⟶ Δ[a]) [Fibration p]

/-- The fibre `F = p⁻¹(0)` of `p` over the vertex `0`. -/
abbrev fib : P.Subcomplex := fibre p (v0 a)

/-- A homotopy between morphisms of simplicial sets from its underlying map. -/
@[simps]
def mkHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext _ ⟨x, _⟩
    exact x.2.elim

/-! ### Step 1: the lift `H` and the retraction `r` -/

lemma exists_liftH : ∃ H : P ⊗ Δ[1] ⟶ P, ι₁ ≫ H = 𝟙 P ∧
    (fib p).ι ▷ _ ≫ H = fst _ _ ≫ (fib p).ι ∧ H ≫ p = p ▷ Δ[1] ≫ contractZero a :=
  homotopy_extension₁ (A := fib p) p (fst _ _ ≫ (fib p).ι) (𝟙 P) (by simp)
    (p ▷ Δ[1] ≫ contractZero a) (by rw [ι₁_comp_assoc, ι₁_contractZero]; simp)
    (by
      rw [← comp_whiskerRight_assoc, fibre_ι_comp, const_whiskerRight_contractZero,
        Category.assoc, fibre_ι_comp, comp_const])

/-- The lift `H(e, t)` of `h(p e, t)` with terminal value `e`, constant on `F ⊗ Δ[1]`. -/
noncomputable def liftH : P ⊗ Δ[1] ⟶ P := (exists_liftH p).choose

@[reassoc (attr := simp)]
lemma ι₁_liftH : ι₁ ≫ liftH p = 𝟙 P := (exists_liftH p).choose_spec.1

@[reassoc (attr := simp)]
lemma fib_whiskerRight_liftH : (fib p).ι ▷ _ ≫ liftH p = fst _ _ ≫ (fib p).ι :=
  (exists_liftH p).choose_spec.2.1

@[reassoc (attr := simp)]
lemma liftH_comp : liftH p ≫ p = p ▷ Δ[1] ≫ contractZero a :=
  (exists_liftH p).choose_spec.2.2

/-- The retraction `r = H(-, 0) : P ⟶ F`. -/
noncomputable def retr : P ⟶ (fib p : SSet.{u}) :=
  liftFibre (v0 a) (ι₀ ≫ liftH p) (by
    rw [Category.assoc, liftH_comp, ι₀_comp_assoc, ι₀_contractZero, comp_const])

@[reassoc (attr := simp)]
lemma retr_ι : retr p ≫ (fib p).ι = ι₀ ≫ liftH p := rfl

@[reassoc (attr := simp)]
lemma ι_retr : (fib p).ι ≫ retr p = 𝟙 _ := by
  rw [← cancel_mono (fib p).ι, Category.assoc, retr_ι, ← ι₀_comp_assoc,
    fib_whiskerRight_liftH, ι₀_fst_assoc, Category.id_comp]

/-! ### Step 2: the lift `K` and the inclusion `incl` -/

/-- `F ⊗ {0} ⊆ F ⊗ Δ[a]`. -/
abbrev fibZero : ((fib p : SSet.{u}) ⊗ Δ[a]).Subcomplex := fibre (snd _ _) (v0 a)

lemma exists_liftK : ∃ K : ((fib p : SSet.{u}) ⊗ Δ[a]) ⊗ Δ[1] ⟶ P,
    ι₀ ≫ K = fst _ _ ≫ (fib p).ι ∧
    (fibZero p).ι ▷ _ ≫ K = fst _ _ ≫ (fibZero p).ι ≫ fst _ _ ≫ (fib p).ι ∧
    K ≫ p = snd _ _ ▷ Δ[1] ≫ contractZero a :=
  homotopy_extension₀ (A := fibZero p) p (fst _ _ ≫ (fibZero p).ι ≫ fst _ _ ≫ (fib p).ι)
    (fst _ _ ≫ (fib p).ι) (by simp) (snd _ _ ▷ Δ[1] ≫ contractZero a)
    (by rw [ι₀_comp_assoc, ι₀_contractZero, comp_const, Category.assoc, fibre_ι_comp,
      comp_const])
    (by
      rw [← comp_whiskerRight_assoc, fibre_ι_comp, const_whiskerRight_contractZero]
      simp only [Category.assoc, fibre_ι_comp, comp_const])

/-- The lift `K(f, x, t)` of `h(x, t)` with initial value `f`, constant over `x = 0`. -/
noncomputable def liftK : ((fib p : SSet.{u}) ⊗ Δ[a]) ⊗ Δ[1] ⟶ P := (exists_liftK p).choose

@[reassoc (attr := simp)]
lemma ι₀_liftK : ι₀ ≫ liftK p = fst _ _ ≫ (fib p).ι := (exists_liftK p).choose_spec.1

@[reassoc (attr := simp)]
lemma fibZero_whiskerRight_liftK :
    (fibZero p).ι ▷ _ ≫ liftK p = fst _ _ ≫ (fibZero p).ι ≫ fst _ _ ≫ (fib p).ι :=
  (exists_liftK p).choose_spec.2.1

@[reassoc (attr := simp)]
lemma liftK_comp : liftK p ≫ p = snd _ _ ▷ Δ[1] ≫ contractZero a :=
  (exists_liftK p).choose_spec.2.2

/-- The map `i(f, x) = K(f, x, 1) : F ⊗ Δ[a] ⟶ P` over `Δ[a]`. -/
noncomputable def incl : (fib p : SSet.{u}) ⊗ Δ[a] ⟶ P := ι₁ ≫ liftK p

@[reassoc (attr := simp)]
lemma incl_comp : incl p ≫ p = snd _ _ := by
  rw [incl, Category.assoc, liftK_comp, ι₁_comp_assoc, ι₁_contractZero, Category.comp_id]

/-- The map `(r, p) : P ⟶ F ⊗ Δ[a]` over `Δ[a]`. -/
noncomputable def rp : P ⟶ (fib p : SSet.{u}) ⊗ Δ[a] := lift (retr p) p

@[reassoc (attr := simp)]
lemma rp_snd : rp p ≫ snd _ _ = p := lift_snd _ _

@[reassoc (attr := simp)]
lemma rp_fst : rp p ≫ fst _ _ = retr p := lift_fst _ _

/-- The inclusion of `F` at the vertex `j` of `Δ[a]`. -/
noncomputable def vertexIncl (j : (Δ[a] : SSet.{u}) _⦋0⦌) :
    (fib p : SSet.{u}) ⟶ (fib p : SSet.{u}) ⊗ Δ[a] :=
  lift (𝟙 _) (SSet.const j)

/-- The vertex-`0` inclusion followed by `incl` is the fibre inclusion. -/
@[reassoc (attr := simp)]
lemma vertexIncl_zero_incl : vertexIncl p (v0 a) ≫ incl p = (fib p).ι := by
  let j : (fib p : SSet.{u}) ⟶ (fibZero p : SSet.{u}) :=
    liftFibre (v0 a) (vertexIncl p (v0 a)) (lift_snd _ _)
  have hj : j ≫ (fibZero p).ι = vertexIncl p (v0 a) := rfl
  rw [incl, ← hj, Category.assoc, ← ι₁_comp_assoc, fibZero_whiskerRight_liftK,
    ι₁_fst_assoc, ← Category.assoc j, hj, vertexIncl, lift_fst_assoc, Category.id_comp]

/-! ### The homotopy `𝟙 (F ⊗ Δ[a]) ≃ incl ≫ rp` over `Δ[a]` -/

/-- The homotopy `(f, x, t) ↦ (r K(f, x, t), x)`. -/
noncomputable def homotopyInclRp : SSet.Homotopy (𝟙 ((fib p : SSet.{u}) ⊗ Δ[a])) (incl p ≫ rp p) :=
  mkHomotopy (lift (liftK p ≫ retr p) (fst _ _ ≫ snd _ _))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ι₀_liftK_assoc, ι_retr, Category.comp_id,
          Category.id_comp]
      · rw [Category.assoc, lift_snd, ι₀_fst_assoc, Category.id_comp])
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, rp_fst, ← Category.assoc, ← incl]
      · rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.assoc, rp_snd, incl_comp])

@[reassoc (attr := simp)]
lemma homotopyInclRp_h_snd : (homotopyInclRp p).h ≫ snd _ _ = fst _ _ ≫ snd _ _ :=
  lift_snd _ _

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
