module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Basic
public import StableAdams.RingTheory.AdicCompletion.DerivedComplete
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.ModP.TotTower.Exponent
import StableAdams.AlgebraicTopology.Completion.ModP.TotTower.Finiteness
import StableAdams.AlgebraicTopology.Completion.ModP.TotTower.FiniteTowerLimit
import StableAdams.RingTheory.AdicCompletion.DerivedCompleteInverseLimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy groups of the `𝔽_p`-completion of a degreewise finite simplicial set are derived
`p`-complete

For a prime `p`, a pointed simplicial set `(X, x₀)` with finitely many simplices in each degree,
and a vertex `x` of `Tot (C^•_{A_{𝔽_p}} X)`:

* `pow_eq_one_totS_res`: `π_{k+1}(Tot_s C^• X)` has exponent dividing `p ^ (s + 1)`;
* **`isDC_π_tot_of_finite`**: every abelian group `M` with `Multiplicative M ≃* π_{j+1}(Tot C^• X, x)`
  is derived `p`-complete.

The proof: `π_{j+1}(Tot) ≅ lim_s π_{j+1}(Tot_s)` (`mapπ_injective_of_finite`,
`exists_mapπ_eq_of_finite`, by König's lemma, since every `Tot_s` is degreewise finite), and limits
of bounded `p`-groups are derived complete (`DC.isDC_of_tower`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKCoefficient

variable (p : ℕ) [hp : Fact p.Prime] (X : SSet.{u})

lemma fp_natCast_self : (p : Fp.{u} p) = 0 := by
  apply ULift.ext
  change ((p : ℕ) : ZMod p) = 0
  exact ZMod.natCast_self p

instance finite_Fp : Finite (Fp.{u} p) := Finite.of_equiv _ Equiv.ulift.symm

/-- The resolution over `𝔽_p`. -/
abbrev resFp : CosimplicialObject SSet.{u} := resolution (simplicialMonad (Fp.{u} p)) X

omit hp in
lemma kanComplex_totS_res (x₀ : X _⦋0⦌) (s : ℕ) : KanComplex ((TotS s).obj (resFp p X)) :=
  totS_kanComplex (reedyFib_of_linear (Lres (R := Fp.{u} p) X x₀)) s

omit hp in
lemma kanComplex_tot_res (x₀ : X _⦋0⦌) : KanComplex (Tot.obj (resFp p X)) :=
  tot_kanComplex_of_reedyFib _ (reedyFib_of_linear (Lres (R := Fp.{u} p) X x₀))

/-- `π_{k+1}(Tot_s C^• X)` has exponent dividing `p ^ (s + 1)`. -/
theorem pow_eq_one_totS_res (x₀ : X _⦋0⦌) (s k : ℕ) (v : ((TotS s).obj (resFp p X)) _⦋0⦌) :
    letI := kanComplex_totS_res p X x₀ s
    ∀ g : KanCx.π ((TotS s).obj (resFp p X)) (k + 1) v, g ^ (p ^ (s + 1)) = 1 :=
  pow_eq_one_totS (Lres (R := Fp.{u} p) X x₀) p (fp_natCast_self p) s k v

variable [hX : ∀ m : ℕ, Finite (X _⦋m⦌)]

lemma finite_totS_res (s r : ℕ) : Finite (((TotS s).obj (resFp p X)) _⦋r⦌) :=
  finite_totS _ s (fun n _ m => finite_resolution_obj (Fp.{u} p) X n m) r

/-- **Derived `p`-completeness of `π_{j+1}(X^∧_p)`** for a degreewise finite `X`. -/
theorem isDC_π_tot_of_finite (x₀ : X _⦋0⦌) (j : ℕ) (x : (Tot.obj (resFp p X)) _⦋0⦌) {M : Type u}
    [AddCommGroup M]
    (e : letI := kanComplex_tot_res p X x₀
      Multiplicative M ≃* KanCx.π (Tot.obj (resFp p X)) (j + 1) x) : DC.IsDC p M := by
  let _ := kanComplex_tot_res p X x₀
  let _ := fun s => kanComplex_totS_res p X x₀ s
  have hT := TowerLim.ofTot (resFp p X)
  have := fun s => finite_totS_res p X s (j + 1)
  have := fun s => finite_totS_res p X s (j + 1 + 1)
  let G : ℕ → Type u := fun s =>
    KanCx.π ((TotS s).obj (resFp p X)) (j + 1) (((totToTotS s).app _).app _ x)
  let t : ∀ s, G (s + 1) →* G s := fun s => KanCx.mapπHom _ (hT.vertex x s)
  let φ : ∀ s, Multiplicative M →* G s := fun s => (KanCx.mapπHom _ rfl).comp e.toMonoidHom
  refine DC.isDC_of_tower t φ (fun s m => ?_) (fun m hm => ?_) (fun g hg => ?_)
    (fun s g => pow_eq_one_totS_res p X x₀ s j _ g)
  · change KanCx.mapπ _ _ (KanCx.mapπ _ _ (e m)) = KanCx.mapπ _ _ (e m)
    rw [KanCx.mapπ_comp]
    rfl
  · have h1 : e (Multiplicative.ofAdd m) = 1 :=
      mapπ_injective_of_finite hT x (j + 1) _ _ fun s => (hm s).trans (KanCx.mapπ_one _ _).symm
    have h2 : Multiplicative.ofAdd m = 1 := e.injective (h1.trans (map_one e).symm)
    exact h2
  · obtain ⟨b, hb⟩ := exists_mapπ_eq_of_finite hT x (j + 1) g hg
    refine ⟨Multiplicative.toAdd (e.symm b), fun s => ?_⟩
    change KanCx.mapπ _ _ (e (e.symm b)) = g s
    rw [MulEquiv.apply_symm_apply]
    exact hb s

end StableAdams.ArithmeticFractureSquare.ModP
