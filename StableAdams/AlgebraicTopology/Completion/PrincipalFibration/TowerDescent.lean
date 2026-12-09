module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.Product
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.FiberFilling
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiniteDimensionalLifting
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Contractibility by descent along a tower of fibrations with contractible total spaces

Dimensionwise versions of the fibre-filling arguments:

* `FibFillN p y n`, `Fills X n`: boundary `n`-spheres fill in the fibre over `y`, resp. in `X`;
* `fibFillN_of_edge`, `fibFillN_of_connected`: fibre filling in a fixed dimension transports along
  edges of the base;
* `hasLiftingProperty_of_fibFillN`: a Kan fibration whose fibres all fill in dimension `n` lifts
  against `∂Δ[n] ⟶ Δ[n]`;
* **`fills_of_fibration`**: if `E` is contractible and `p : E ⟶ X` lifts against `∂Δ[d]` for all
  `d < m`, then `X` fills in dimension `m` (lift the sphere cell by cell, fill in `E`, project);
* **`contr_tower`**: given Kan complexes `A k` with one component and Kan fibrations
  `E k ⟶ A k` with contractible total spaces whose fibres over a vertex are `A (k + 1)`, every
  `A k` is contractible (`A k` fills in dimension `n + 1` once `A (k + 1)` fills in dimensions
  `≤ n`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- Boundary `n`-spheres in the fibre over `y` fill in that fibre. -/
def FibFillN (y : B _⦋0⦌) (n : ℕ) : Prop :=
  ∀ (t : (∂Δ[n] : SSet.{u}) ⟶ E), t ≫ p = SSet.const y →
    ∃ l : Δ[n] ⟶ E, (∂Δ[n]).ι ≫ l = t ∧ l ≫ p = SSet.const y

/-- Boundary `n`-spheres in `X` fill. -/
def Fills (X : SSet.{u}) (n : ℕ) : Prop :=
  ∀ t : (∂Δ[n] : SSet.{u}) ⟶ X, ∃ l : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ l = t

variable {p}

/-- **Fibre filling in a fixed dimension transports along an edge.** -/
theorem fibFillN_of_edge [Fibration p] (σ : (Δ[1] : SSet.{u}) ⟶ B) {y₀ y₁ : B _⦋0⦌}
    (h₀ : σ.app _ (stdSimplex.obj₀Equiv.symm 0) = y₀)
    (h₁ : σ.app _ (stdSimplex.obj₀Equiv.symm 1) = y₁) (n : ℕ) (h : FibFillN p y₀ n) :
    FibFillN p y₁ n := by
  intro t ht
  let G : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ σ
  have hG₀ : ∀ {L : SSet.{u}}, (ι₀ : L ⟶ L ⊗ Δ[1]) ≫ snd _ _ ≫ σ = SSet.const y₀ := fun {L} => by
    rw [← Category.assoc, ι₀_snd, const_comp, h₀]
  have hG₁ : ∀ {L : SSet.{u}}, (ι₁ : L ⟶ L ⊗ Δ[1]) ≫ snd _ _ ≫ σ = SSet.const y₁ := fun {L} => by
    rw [← Category.assoc, ι₁_snd, const_comp, h₁]
  obtain ⟨T, hT₁, -, hTp⟩ := homotopy_extension₁ (A := (⊥ : (∂Δ[n] : SSet.{u}).Subcomplex)) p
    (CartesianMonoidalCategory.fst _ _ ≫ Subcomplex.isInitialBot.to E) t
    (Subcomplex.isInitialBot.hom_ext _ _) (snd _ _ ≫ σ) (by rw [hG₁, ht]) (by
      ext _ ⟨a, _⟩
      exact a.2.elim)
  obtain ⟨l₀, hl₀, hl₀p⟩ := h (ι₀ ≫ T) (by rw [Category.assoc, hTp, hG₀])
  obtain ⟨ψ, hψ₀, hψ, hψp⟩ := homotopy_extension₀ (A := ∂Δ[n]) p T l₀ hl₀ G
    (by rw [hG₀, hl₀p]) (by
      change (∂Δ[n]).ι ▷ Δ[1] ≫ snd _ _ ≫ σ = T ≫ p
      rw [hTp, ← Category.assoc, whiskerRight_snd])
  refine ⟨ι₁ ≫ ψ, ?_, ?_⟩
  · rw [← Category.assoc, ← ι₁_comp, Category.assoc, hψ, hT₁]
  · rw [Category.assoc, hψp, hG₁]

/-- Over a connected Kan base, fibre filling in dimension `n` at one vertex gives it at every
vertex. -/
theorem fibFillN_of_connected [Fibration p] [KanComplex B] (h0 : Subsingleton B.π₀)
    {y₀ : B _⦋0⦌} (n : ℕ) (h : FibFillN p y₀ n) (y : B _⦋0⦌) : FibFillN p y n := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_edge_of_π₀ h0 y₀ y
  exact fibFillN_of_edge σ hσ0 hσ1 n h

/-- **A Kan fibration whose fibres fill in dimension `n` lifts against `∂Δ[n] ⟶ Δ[n]`.** -/
theorem hasLiftingProperty_of_fibFillN [Fibration p] (n : ℕ) (hF : ∀ y, FibFillN p y n) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p := by
  refine ⟨fun {t b} sq => ?_⟩
  let G : Δ[n] ⊗ Δ[1] ⟶ B := contractLast n ≫ b
  obtain ⟨T, hT₀, hTp⟩ := exists_path_lift p t ((∂Δ[n]).ι ▷ Δ[1] ≫ G)
    (by rw [ι₀_comp_assoc, ι₀_contractLast_assoc, sq.w])
  let y : B _⦋0⦌ := b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))
  obtain ⟨l₁, hl₁, hl₁p⟩ := hF y (ι₁ ≫ T) (by
    rw [Category.assoc, hTp, ι₁_comp_assoc, ι₁_contractLast_assoc, const_comp, comp_const])
  obtain ⟨ψ, hψ₁, hψ, hψp⟩ := homotopy_extension₁ (A := ∂Δ[n]) p T l₁ hl₁ G
    (by rw [hl₁p, ι₁_contractLast_assoc, const_comp]) hTp.symm
  exact ⟨⟨{ l := ι₀ ≫ ψ
            fac_left := by rw [← ι₀_comp_assoc, hψ, hT₀]
            fac_right := by rw [Category.assoc, hψp, ι₀_contractLast_assoc] }⟩⟩

/-- **Filling in the base from a contractible total space.** -/
theorem fills_of_fibration (hE : Contr E) (m : ℕ)
    (hp : ∀ d < m, HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι p) : Fills B m := by
  intro t
  -- lift the sphere to `E`
  have ht : ∃ t' : (∂Δ[m] : SSet.{u}) ⟶ E, t' ≫ p = t := by
    obtain _ | d := m
    · obtain ⟨e⟩ := Milnor.nonempty_of_rlp_I hE
      exact ⟨SSet.const e, boundary.hom_ext₀⟩
    · have : HasLiftingProperty (⊥ : (∂Δ[d + 1] : SSet.{u}).Subcomplex).ι p :=
        hasLiftingProperty_of_mono_of_hasDimensionLE _ d p fun d' hd' => hp d' (by omega)
      have sq : CommSq (Subcomplex.isInitialBot.to E) (⊥ : (∂Δ[d + 1] : SSet.{u}).Subcomplex).ι p t :=
        ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
      exact ⟨sq.lift, sq.fac_right⟩
  obtain ⟨t', ht'⟩ := ht
  -- fill in `E` and project
  have := hE _ (boundary_ι_mem_I m)
  have sq : CommSq t' (∂Δ[m]).ι (stdSimplex.isTerminalObj₀.from E)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift ≫ p, by rw [← Category.assoc, sq.fac_left, ht']⟩

/-- A simplicial set filling all boundary spheres is contractible. -/
theorem contr_of_fills {X : SSet.{u}} (h : ∀ n, Fills X n) : Contr X := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} _ => ?_⟩
  obtain ⟨l, hl⟩ := h n t
  exact ⟨⟨{ l := l
            fac_left := hl
            fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩

/-- Filling in the fibre subcomplex gives fibre filling. -/
theorem fibFillN_of_fills (y : B _⦋0⦌) (n : ℕ) (h : Fills (fibre p y : SSet.{u}) n) :
    FibFillN p y n := by
  intro t ht
  obtain ⟨l, hl⟩ := h (liftFibre y t ht)
  refine ⟨l ≫ (fibre p y).ι, ?_, ?_⟩
  · rw [← Category.assoc, hl, liftFibre_ι]
  · rw [Category.assoc, fibre_ι_comp, comp_const]

lemma fills_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (n : ℕ) (h : Fills X n) : Fills Y n := by
  intro t
  obtain ⟨l, hl⟩ := h (t ≫ e.inv)
  exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]⟩

/-- **Contractibility down a tower of fibrations with contractible total spaces.** -/
theorem contr_tower (A Etot : ℕ → SSet.{u}) [∀ k, KanComplex (A k)] (q : ∀ k, Etot k ⟶ A k)
    [∀ k, Fibration (q k)] (hE : ∀ k, Contr (Etot k)) (a₀ : ∀ k, A k _⦋0⦌)
    (hconn : ∀ k, Subsingleton (A k).π₀) (fib : ∀ k, (fibre (q k) (a₀ k) : SSet.{u}) ≅ A (k + 1))
    (k : ℕ) : Contr (A k) := by
  have key : ∀ n k, ∀ m ≤ n, Fills (A k) m := by
    intro n
    induction n with
    | zero =>
      intro k m hm
      obtain rfl : m = 0 := by omega
      exact fills_of_fibration (p := q k) (hE k) 0 fun d hd => absurd hd (Nat.not_lt_zero d)
    | succ n ih =>
      intro k m hm
      refine fills_of_fibration (p := q k) (hE k) m fun d hd => hasLiftingProperty_of_fibFillN d ?_
      exact fibFillN_of_connected (hconn k) d
        (fibFillN_of_fills (a₀ k) d (fills_of_iso (fib k).symm d (ih (k + 1) d (by omega))))
  exact contr_of_fills fun n => key n k n le_rfl

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
