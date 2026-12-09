module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechCrossEffect
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.MagicExactSequenceTot
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechCrossEffectHomology
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPieceExact
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.TotConnectivity
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity of the magic kernels and the principal fibre comparison

For `q : E ⟶ B` surjective in every degree, over a field `F` of characteristic zero with `ℚ ↠ F`,
with every Čech stage `CechX m E` connected in reduced homology:

* `U'f k` (`U'_0 = ker C^•(q)`, `U'_{k+1} = U_{k+1} ∩ ker d_0`), `magicF k : U_{k+1} ⟶ U'_k`
  and `magicInclF k : U'_{k+1} ⟶ U_{k+1}`, an exact sequence for each `k`;
* **`normS_U'f_vanish`**: `H_j(N^{s+1} U'_k) = 0` for `j ≤ s + 1` (induction on `j` along the
  long exact sequences of the normalized magic sequences), and `M0_U'f_vanish`;
* **`subsingleton_π₀_tot_U'f`**: every `Tot U'_k` has one component;
* **`principal_fibre_comparison`**: for a principal `q` with fibre `(Ω, ω₀)`, both
  `Tot U_1 ⟶ Tot C^• Ω` and `Tot U_1 ⟶ Tot U'_0` (the latter the fibre over zero of
  `Tot C^• E ⟶ Tot C^• B`) are trivial fibrations.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
 StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  SSet SSet.modelCategoryQuillen

section Seq

variable {R : Type u} [CommRing R] {E B : SSet.{u}} (q : E ⟶ B) (e₀ : E _⦋0⦌)

variable (R) in
/-- `U'_k`. -/
def U'f (k : ℕ) : (RCech R k (Eov q e₀)).SubFam :=
  match k with
  | 0 => U'0 R q e₀
  | k + 1 => U'succ R q e₀ k

variable (R) in
/-- `d_0 : U_{k+1} ⟶ U'_k`. -/
def magicF (k : ℕ) :
    PtLin.Hom (PtLin.sub (CFCech R (k + 1) (Eov q e₀))) (PtLin.sub (U'f R q e₀ k)) :=
  match k with
  | 0 => magicHom0 R q e₀
  | k + 1 => magicHom R q e₀ k

variable (R) in
/-- `U'_{k+1} ⟶ U_{k+1}`. -/
def magicInclF (k : ℕ) :
    PtLin.Hom (PtLin.sub (U'f R q e₀ (k + 1))) (PtLin.sub (CFCech R (k + 1) (Eov q e₀))) :=
  match k with
  | 0 => magicIncl0 R q e₀
  | k + 1 => magicIncl R q e₀ k

lemma magicF_surjective (hq : ∀ p, Function.Surjective (q.app p)) (k n : ℕ)
    (p : SimplexCategoryᵒᵖ) : Function.Surjective ((magicF R q e₀ k).h.fL n p) := by
  cases k with
  | zero => exact magicHom0_surjective hq n p
  | succ k => exact magicHom_surjective hq k n p

lemma magicInclF_injective (k m : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Injective ((magicInclF R q e₀ k).h.fL m p) := by
  cases k with
  | zero =>
    change Function.Injective ((magicIncl0 R q e₀).h.fL m p)
    exact fun x y hxy => Subtype.ext ((PtLin.subLe_fL_val _ m p x).symm.trans
      ((congrArg Subtype.val hxy).trans (PtLin.subLe_fL_val _ m p y)))
  | succ k =>
    change Function.Injective ((magicIncl R q e₀ k).h.fL m p)
    exact fun x y hxy => Subtype.ext ((PtLin.subLe_fL_val _ m p x).symm.trans
      ((congrArg Subtype.val hxy).trans (PtLin.subLe_fL_val _ m p y)))

lemma magicF_comp (k m : ℕ) (p : SimplexCategoryᵒᵖ) (x) :
    (magicF R q e₀ k).h.fL m p ((magicInclF R q e₀ k).h.fL m p x) = 0 := by
  cases k with
  | zero =>
    change (magicHom0 R q e₀).h.fL m p ((magicIncl0 R q e₀).h.fL m p x) = 0
    exact Subtype.ext (((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).trans
      (congrArg _ (PtLin.subLe_fL_val _ m p x))).trans
        (LinearMap.mem_ker.1 (Submodule.mem_inf.1 x.2).2))
  | succ k =>
    change (magicHom R q e₀ k).h.fL m p ((magicIncl R q e₀ k).h.fL m p x) = 0
    exact Subtype.ext (((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).trans
      (congrArg _ (PtLin.subLe_fL_val _ m p x))).trans
        (LinearMap.mem_ker.1 (Submodule.mem_inf.1 x.2).2))

lemma magicF_exact (k m : ℕ) (p : SimplexCategoryᵒᵖ) (x)
    (hx : (magicF R q e₀ k).h.fL m p x = 0) : ∃ y, (magicInclF R q e₀ k).h.fL m p y = x := by
  cases k with
  | zero =>
    change (magicHom0 R q e₀).h.fL m p x = 0 at hx
    change ∃ y, (magicIncl0 R q e₀).h.fL m p y = x
    exact ⟨⟨x.1, Submodule.mem_inf.2 ⟨x.2, LinearMap.mem_ker.2
      ((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).symm.trans (congrArg Subtype.val hx))⟩⟩,
        Subtype.ext (PtLin.subLe_fL_val _ m p _)⟩
  | succ k =>
    change (magicHom R q e₀ k).h.fL m p x = 0 at hx
    change ∃ y, (magicIncl R q e₀ k).h.fL m p y = x
    exact ⟨⟨x.1, Submodule.mem_inf.2 ⟨x.2, LinearMap.mem_ker.2
      ((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).symm.trans (congrArg Subtype.val hx))⟩⟩,
        Subtype.ext (PtLin.subLe_fL_val _ m p _)⟩

end Seq

section Conn

variable {F : Type u} [Field F] [CharZero F] (hF : ∀ c : F, ∃ q : ℚ, (q : F) = c)
  {E B : SSet.{u}} (q : E ⟶ B) (e₀ : E _⦋0⦌) (hq : ∀ p, Function.Surjective (q.app p))
  (hX : ∀ m, Subsingleton ((moore (V F (CechX m (Eov q e₀)).V)).homology 0))

include hF hq hX in
/-- **The normalized pieces of the magic kernels are `(s+1)`-acyclic.** -/
theorem normS_U'f_vanish (j : ℕ) : ∀ (k s : ℕ), j ≤ s + 1 →
    Subsingleton ((moore (normS (PtLin.sub (U'f F q e₀ k)).L s)).homology j) := by
  induction j with
  | zero =>
    intro k s _
    exact subsingleton_homology_normS_zero (g := magicF F q e₀ k) (magicF_surjective q e₀ hq k) s
      (normS_cfCech_vanish hF (k + 1) (LiftOv.self q e₀) (hX (k + 1)) s 0 (by omega))
  | succ j ih =>
    intro k s hj
    exact subsingleton_homology_normS_succ (magicInclF F q e₀ k) (magicF F q e₀ k)
      (magicInclF_injective q e₀ k) (magicF_comp q e₀ k) (magicF_exact q e₀ k)
      (magicF_surjective q e₀ hq k) s j
      (normS_cfCech_vanish hF (k + 1) (LiftOv.self q e₀) (hX (k + 1)) s (j + 1) hj)
      (ih (k + 1) s (by omega))

include hq hX in
omit [CharZero F] in
/-- **The level-zero pieces of the magic kernels are connected.** -/
theorem M0_U'f_vanish (k : ℕ) :
    Subsingleton ((moore ((PtLin.sub (U'f F q e₀ k)).L.M 0)).homology 0) :=
  subsingleton_homology_M0 (g := magicF F q e₀ k) (magicF_surjective q e₀ hq k)
    (M0_cfCech_vanish (k + 1) (LiftOv.self q e₀) (hX (k + 1)))

include hF hq hX in
/-- **Every `Tot U'_k` has one component.** -/
theorem subsingleton_π₀_tot_U'f (k : ℕ) :
    Subsingleton (Tot.obj (PtLin.sub (U'f F q e₀ k)).Z).π₀ :=
  subsingleton_π₀_tot (PtLin.sub (U'f F q e₀ k)).L (M0_U'f_vanish q e₀ hq hX k)
    fun s j hj => normS_U'f_vanish hF q e₀ hq hX j k s hj

variable {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌} (P : PrincipalAct q e₀ Ω ω₀)

include hF hq hX P in
/-- **The principal fibre comparison.** For a principal `q` with fibre `(Ω, ω₀)`, surjective in
every degree and with connected Čech stages, `Tot U_1 ⟶ Tot C^• Ω` and `Tot U_1 ⟶ Tot U'_0` are
trivial fibrations; `Tot U'_0` is the fibre over zero of `Tot C^•(q)`. -/
theorem principal_fibre_comparison :
    I.rlp (Tot.map (g1Cech (R := F) P (LiftOv.self q e₀)).φ) ∧
      I.rlp (Tot.map (magicHom0 F q e₀).φ) := by
  refine ⟨rlp_I_tot_g1Cech P _, ?_⟩
  have hU : ∀ k, Contr (Tot.obj (PtLin.sub (CFCech F (k + 2) (Eov q e₀))).Z) := fun k =>
    contr_tot_cfCech P (k + 2) (by omega) (LiftOv.self q e₀)
  have hcontr := contr_tot_U'succ hq (fun k => subsingleton_π₀_tot_U'f hF q e₀ hq hX (k + 1)) hU 0
  exact rlp_I_tot_magicHom0 hq hcontr (subsingleton_π₀_tot_U'f hF q e₀ hq hX 0)

end Conn

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
