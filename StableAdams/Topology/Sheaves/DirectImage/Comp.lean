module

public import StableAdams.Topology.Sheaves.DirectImage.StalkwiseVanishing
public import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisExactness
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.Leray.R1Singular
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of Leray degeneration

The Leray degeneration equivalence
`Ext^{n+1}(ℤ_V, f_* F) ≃+ Ext^{n+1}(ℤ_{f⁻¹V}, F)` commutes with restriction along `V ≤ W`, for arbitrary
continuous maps and arbitrary abelian sheaves.

* `extSecEquiv_pushExtEquivSucc`, **`pushExtEquivSucc_natural`**, **`pushExtEquiv'_natural`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

section general

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  {R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ}
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (η : F ⟶ R.X 0)
  (wη : η ≫ R.d 0 1 = 0) (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) (R.X p))
  (hexP : ∀ n, (ShortComplex.mk ((pushCx f R).d n (n + 1)) ((pushCx f R).d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

include hfl hexP in
lemma extSecEquiv_pushExtEquivSucc (V : Opens Y) (n : ℕ) (x : Ext.{u} (freeOpen V) ((pushF f).obj F) (n + 1)) :
    extSecEquiv hfl η wη hη hex₀ hex _ n (pushExtEquivSucc f η wη V hη hex₀ hex hfl hexP n x) =
      secHPushEquiv f R V (n + 1) (extSecEquiv (isFlasque_pushCx f hfl) (pushη f η) (pushη_d f η wη)
        (mono_pushη f η hη) (pushη_exact f η wη hη hex₀) hexP V n x) :=
  AddEquiv.apply_symm_apply _ _

include hfl hexP in
/-- **Leray degeneration commutes with restriction.** -/
theorem pushExtEquivSucc_natural {V W : Opens Y} (h : V ≤ W) (n : ℕ)
    (x : Ext.{u} (freeOpen W) ((pushF f).obj F) (n + 1)) :
    pushExtEquivSucc f η wη V hη hex₀ hex hfl hexP n (extRes h x) =
      extRes ((Opens.map f).monotone h) (pushExtEquivSucc f η wη W hη hex₀ hex hfl hexP n x) := by
  apply (extSecEquiv hfl η wη hη hex₀ hex _ n).injective
  have hP := extSecEquiv_natural (isFlasque_pushCx f hfl) (pushη f η) (pushη_d f η wη)
    (mono_pushη f η hη) (pushη_exact f η wη hη hex₀) hexP (homOfLE h) n x
  have hR := extSecEquiv_natural hfl η wη hη hex₀ hex (homOfLE ((Opens.map f).monotone h)) n
    (pushExtEquivSucc f η wη W hη hex₀ hex hfl hexP n x)
  refine (extSecEquiv_pushExtEquivSucc f η wη hη hex₀ hex hfl hexP V n (extRes h x)).trans ?_
  refine ((congrArg (secHPushEquiv f R V (n + 1)) hP).trans (secHPushEquiv_natural f R (homOfLE h) n _)).trans ?_
  refine Eq.trans ?_ hR.symm
  exact congrArg (secHRes R _ n) (extSecEquiv_pushExtEquivSucc f η wη hη hex₀ hex hfl hexP W n x).symm

end general

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- **Unconditional Leray degeneration commutes with restriction.** -/
theorem pushExtEquiv'_natural (hR : ∀ n, ExtLocVanish f F n) {V W : Opens Y} (h : V ≤ W) (n : ℕ)
    (x : Ext.{u} (freeOpen W) ((pushF f).obj F) (n + 1)) :
    pushExtEquiv' f F hR V n (extRes h x) = extRes ((Opens.map f).monotone h) (pushExtEquiv' f F hR W n x) :=
  pushExtEquivSucc_natural f (injη F) (injη_d F) (mono_injη F) (injη_exact F) (injRes_exact F) (injRes_flasque F)
    _ h n x

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
