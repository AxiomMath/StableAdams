module

public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegreeRestriction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sheaf cohomology as section cohomology of a flasque coresolution

For an abelian sheaf `F` with a flasque coresolution `R^•` and an open `W`,
`Ext^{n+1}(ℤ_W, F) ≃+ H^{n+1}(R^•(W))` (`extSecEquiv`), naturally in `W` (`extSecEquiv_natural`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}}

variable (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
  (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) (R.X p))

variable {R} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (η : F ⟶ R.X 0)
  (wη : η ≫ R.d 0 1 = 0) (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

include hfl in
/-- **Sheaf cohomology as section cohomology of a flasque coresolution.** -/
def extSecEquiv (W : Opens X) (n : ℕ) : Ext.{u} (freeOpen W) F (n + 1) ≃+ secH R W (n + 1) :=
  (flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl W n).symm.trans (cohEquivSecH R W (n + 1))

include hfl in
lemma extSecEquiv_natural {V W : Opens X} (h : V ⟶ W) (n : ℕ) (x : Ext.{u} (freeOpen W) F (n + 1)) :
    extSecEquiv hfl η wη hη hex₀ hex V n ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)) =
      secHRes R h n (extSecEquiv hfl η wη hη hex₀ hex W n x) := by
  have hacyc : ∀ (W : Opens X) (p q : ℕ) (y : Ext.{u} (freeOpen W) (R.X p) (q + 1)), y = 0 :=
    fun W p q y => @ext_succ_eq_zero_of_isFlasque X W q (R.X p) (hfl p) y
  have hA : (flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl V n).symm ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)) =
      CoResolution.cohPre R (freeOpenMap h) (n + 1) ((flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl W n).symm x) := by
    apply (flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl V n).injective
    rw [AddEquiv.apply_symm_apply]
    have := CoResolution.cohEquivExtSucc_natural (freeOpenMap h) hη hex₀ hex (hacyc W) (hacyc V) n
      ((flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl W n).symm x)
    refine Eq.trans ?_ this.symm
    exact congrArg (CoResolution.pre (freeOpenMap h))
      ((flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl W n).apply_symm_apply x).symm
  show cohEquivSecH R V (n + 1) ((flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl V n).symm
      ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _))) =
    secHRes R h n (cohEquivSecH R W (n + 1) ((flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl W n).symm x))
  rw [hA, cohEquivSecH_natural]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
