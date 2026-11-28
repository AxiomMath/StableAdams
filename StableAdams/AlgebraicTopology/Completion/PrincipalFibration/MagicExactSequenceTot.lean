module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.MagicExactSequence
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.TowerDescent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.FiberFilling
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The magic exact sequence under `Tot`

For `q : E ⟶ B` surjective in every simplicial degree:

* `magicHom k : U_{k+2} ⟶ U'_{k+1}` and `magicHom0 : U_1 ⟶ U'_0`, the restrictions of `d_0`, are
  surjective linear maps (`magicHom_surjective`, `magicHom0_surjective`), so their `Tot` are Kan
  fibrations;
* their kernels are `U'_{k+2}`, resp. `U'_1`, so `Tot U'_{k+2}` (resp. `Tot U'_1`) is the fibre over
  zero (`magicFibIso`, `magicFibIso0`);
* **`contr_tot_U'succ`**: if every `Tot U'_{k+1}` has one component and every `Tot U_{k+2}` is
  contractible, then every `Tot U'_{k+1}` is contractible (descent, `contr_tower`);
* **`rlp_I_tot_magicHom0`**: if moreover `Tot U'_0` has one component, `Tot U_1 ⟶ Tot U'_0` is a
  trivial fibration.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness SSet
  SSet.modelCategoryQuillen

variable {R : Type u} [CommRing R] {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌}

variable (R q e₀) in
/-- `d_0 : U_{k+2} ⟶ U'_{k+1}`. -/
def magicHom (k : ℕ) :
    PtLin.Hom (PtLin.sub (CFCech R (k + 2) (Eov q e₀))) (PtLin.sub (U'succ R q e₀ k)) :=
  (d0Hom R q e₀ (k + 1)).restrictSub _ _ fun m p x hx => magic_mem_succ k m p x hx

variable (R q e₀) in
/-- `d_0 : U_1 ⟶ U'_0`. -/
def magicHom0 : PtLin.Hom (PtLin.sub (CFCech R 1 (Eov q e₀))) (PtLin.sub (U'0 R q e₀)) :=
  (d0Hom R q e₀ 0).restrictSub _ _ fun m p x hx => magic_mem_zero m p x hx

/-- **`d_0 : U_{k+2} ⟶ U'_{k+1}` is surjective.** -/
lemma magicHom_surjective (hq : ∀ p, Function.Surjective (q.app p)) (k n : ℕ)
    (p : SimplexCategoryᵒᵖ) : Function.Surjective ((magicHom R q e₀ k).h.fL n p) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, hxy⟩ := magic_surj_succ (e₀ := e₀) (fun b => (hq p b).choose)
    (fun b => (hq p b).choose_spec) k n y hy
  exact ⟨⟨x, hx⟩, Subtype.ext ((PtLin.Hom.restrictSub_fL_val _ _ _ _ n p _).trans hxy)⟩

/-- **`d_0 : U_1 ⟶ U'_0` is surjective.** -/
lemma magicHom0_surjective (hq : ∀ p, Function.Surjective (q.app p)) (n : ℕ)
    (p : SimplexCategoryᵒᵖ) : Function.Surjective ((magicHom0 R q e₀).h.fL n p) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, hxy⟩ := magic_surj_zero (e₀ := e₀) (fun b => (hq p b).choose)
    (fun b => (hq p b).choose_spec) n y hy
  exact ⟨⟨x, hx⟩, Subtype.ext ((PtLin.Hom.restrictSub_fL_val _ _ _ _ n p _).trans hxy)⟩

variable (R q e₀) in
/-- The inclusion `U'_{k+2} ⟶ U_{k+2}`. -/
def magicIncl (k : ℕ) :
    PtLin.Hom (PtLin.sub (U'succ R q e₀ (k + 1))) (PtLin.sub (CFCech R (k + 2) (Eov q e₀))) :=
  PtLin.subLe (A := RCech R (k + 2) (Eov q e₀)) fun _ _ _ h => h.1

variable (R q e₀) in
/-- The inclusion `U'_1 ⟶ U_1`. -/
def magicIncl0 :
    PtLin.Hom (PtLin.sub (U'succ R q e₀ 0)) (PtLin.sub (CFCech R 1 (Eov q e₀))) :=
  PtLin.subLe (A := RCech R 1 (Eov q e₀)) fun _ _ _ h => h.1

/-- **`Tot U'_{k+2}` is the fibre of `Tot U_{k+2} ⟶ Tot U'_{k+1}` over zero.** -/
def magicFibIso (k : ℕ) : Tot.obj (PtLin.sub (U'succ R q e₀ (k + 1))).Z ≅
    (fibre (Tot.map (magicHom R q e₀ k).φ) (PtLin.sub (U'succ R q e₀ k)).totZero : SSet.{u}) :=
  PtLin.totFibIso_of_exact (magicIncl R q e₀ k) (magicHom R q e₀ k)
    (fun m p x y hxy => Subtype.ext ((PtLin.subLe_fL_val _ m p x).symm.trans
      ((congrArg Subtype.val hxy).trans (PtLin.subLe_fL_val _ m p y))))
    (fun m p x => Subtype.ext (((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).trans
      (congrArg _ (PtLin.subLe_fL_val _ m p x))).trans
        (LinearMap.mem_ker.1 (Submodule.mem_inf.1 x.2).2)))
    (fun m p x hx0 => ⟨⟨x.1, Submodule.mem_inf.2 ⟨x.2, LinearMap.mem_ker.2
      ((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).symm.trans (congrArg Subtype.val hx0))⟩⟩,
        Subtype.ext (PtLin.subLe_fL_val _ m p _)⟩)

/-- **`Tot U'_1` is the fibre of `Tot U_1 ⟶ Tot U'_0` over zero.** -/
def magicFibIso0 : Tot.obj (PtLin.sub (U'succ R q e₀ 0)).Z ≅
    (fibre (Tot.map (magicHom0 R q e₀).φ) (PtLin.sub (U'0 R q e₀)).totZero : SSet.{u}) :=
  PtLin.totFibIso_of_exact (magicIncl0 R q e₀) (magicHom0 R q e₀)
    (fun m p x y hxy => Subtype.ext ((PtLin.subLe_fL_val _ m p x).symm.trans
      ((congrArg Subtype.val hxy).trans (PtLin.subLe_fL_val _ m p y))))
    (fun m p x => Subtype.ext (((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).trans
      (congrArg _ (PtLin.subLe_fL_val _ m p x))).trans
        (LinearMap.mem_ker.1 (Submodule.mem_inf.1 x.2).2)))
    (fun m p x hx0 => ⟨⟨x.1, Submodule.mem_inf.2 ⟨x.2, LinearMap.mem_ker.2
      ((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).symm.trans (congrArg Subtype.val hx0))⟩⟩,
        Subtype.ext (PtLin.subLe_fL_val _ m p _)⟩)

/-- **The `U'_{k+1}` are contractible under `Tot`**, given connectivity and the contractibility of
the `Tot U_{k+2}`. -/
theorem contr_tot_U'succ (hq : ∀ p, Function.Surjective (q.app p))
    (hconn : ∀ k, Subsingleton (Tot.obj (PtLin.sub (U'succ R q e₀ k)).Z).π₀)
    (hU : ∀ k, Contr (Tot.obj (PtLin.sub (CFCech R (k + 2) (Eov q e₀))).Z)) (k : ℕ) :
    Contr (Tot.obj (PtLin.sub (U'succ R q e₀ k)).Z) := by
  have : ∀ k, Fibration (Tot.map (magicHom R q e₀ k).φ) := fun k =>
    PtLin.fibration_tot_of_surjective _ (magicHom_surjective hq k)
  exact contr_tower (fun k => Tot.obj (PtLin.sub (U'succ R q e₀ k)).Z)
    (fun k => Tot.obj (PtLin.sub (CFCech R (k + 2) (Eov q e₀))).Z)
    (fun k => Tot.map (magicHom R q e₀ k).φ) hU (fun k => (PtLin.sub (U'succ R q e₀ k)).totZero)
    hconn (fun k => (magicFibIso k).symm) k

lemma fills_of_contr {X : SSet.{u}} (h : Contr X) (n : ℕ) : Fills X n := by
  intro t
  have := h _ (boundary_ι_mem_I n)
  have sq : CommSq t (∂Δ[n]).ι (stdSimplex.isTerminalObj₀.from X)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **`Tot U_1 ⟶ Tot U'_0` is a trivial fibration** once `Tot U'_1` is contractible and `Tot U'_0`
has one component. -/
theorem rlp_I_tot_magicHom0 (hq : ∀ p, Function.Surjective (q.app p))
    (h1 : Contr (Tot.obj (PtLin.sub (U'succ R q e₀ 0)).Z))
    (h0 : Subsingleton (Tot.obj (PtLin.sub (U'0 R q e₀)).Z).π₀) :
    I.rlp (Tot.map (magicHom0 R q e₀).φ) := by
  have := PtLin.fibration_tot_of_surjective _ (magicHom0_surjective (R := R) (e₀ := e₀) hq)
  exact rlp_I_of_fibFill h0 (y₀ := (PtLin.sub (U'0 R q e₀)).totZero) fun n =>
    fibFillN_of_fills _ n (fills_of_iso magicFibIso0 n (fills_of_contr h1 n))

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
