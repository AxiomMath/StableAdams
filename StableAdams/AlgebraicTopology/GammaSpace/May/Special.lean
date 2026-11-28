module

public import StableAdams.AlgebraicTopology.GammaSpace.May.SingularNerve
public import StableAdams.AlgebraicTopology.GammaSpace.May.LevelOne
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.RegularBarKSpace
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Segal map of the singular-nerve May Γ-space and specialness

* `pullback_proj`: the pointed inverse image of `{0, 1}` under `pᵢ : 𝐧 → 𝟏` is `{0, i + 1}`;
* **`reindex_proj_eps`**: `ε ∘ pᵢ^𝒜 = prᵢ₊₁ ∘ P` as continuous internal functors, `P` the singleton
  restriction;
* `segalPsi n : (B_sing 𝒜)^{𝐧∖0} ⟶ (B_sing 𝒜(𝟏))ⁿ`, `x ↦ (B_sing σ (x_{i+1}))ᵢ`, an isomorphism (`isIso_segalPsi`);
* **`segalMap_eq`**: `segalMap n = B_sing(P) ≫ piSingMap ≫ segalPsi n` (the actual Segal map);
* **`isWeak_restriction`**: `B_sing(P)` is weak — `mayProduct_singular` (continuous section `J`,
  `B_sing J ≫ B_sing P = 1`, based forward contraction `γ : 1 ⇒ JP`) and `isWeak_of_section`;
* **`maySingGamma_isSpecial`**: the singular-nerve May Γ-space is special (`GammaSpace.IsSpecial`).
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable (P : ContPermCat.{u})

/-- The singleton `{0, i + 1}` of `𝐧`. -/
def succS {n : ℕ} (i : Fin n) : {s : Fin (n + 1) // s ≠ 0} := ⟨i.succ, Fin.succ_ne_zero i⟩

theorem pullback_proj {n : ℕ} (i : Fin n) :
    pullback (a₀ := (0 : Fin (n + 1))) (FinPt.proj n i).toFun 0 (single oneS) = single (succS i) := by
  refine RigidSubset.ext ?_
  ext a
  rw [mem_pullback]
  simp only [single, oneS, succS, Finset.mem_insert, Finset.mem_singleton, FinPt.proj]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · right
      by_contra hne
      exact h' (by simp [hne])
  · rintro (h | h)
    · exact Or.inl h
    · right; subst h; simp

/-- **`ε ∘ pᵢ^𝒜 = prᵢ₊₁ ∘ P`.** -/
theorem reindex_proj_eps {n : ℕ} (i : Fin n) :
    (arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.proj n i))).comp (epsOne P) =
      (restrictionCont P (Fin (n + 1)) 0).comp (piProj P.toContArrowCat _ (succS i)) := by
  refine ContArrowFunctor.ext' (funext fun a => ?_) (funext fun f => ?_)
  · change (show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (pullback (FinPt.proj n i).toFun 0 (single oneS)) =
      (show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (single (succS i))
    rw [pullback_proj]
  · change (show MayArr P.toPermCat (Fin (n + 1)) 0 from f).cv (pullback (FinPt.proj n i).toFun 0 (single oneS)) =
      (show MayArr P.toPermCat (Fin (n + 1)) 0 from f).cv (single (succS i))
    rw [pullback_proj]

/-- `x ↦ (B_sing σ (x_{i+1}))ᵢ`. -/
def segalPsi (n : ℕ) :
    piSSet {s : Fin (n + 1) // s ≠ 0} P.toContArrowCat.singNerve ⟶
      SSetPow (mayContPermCat P (Fin 2) 0).toContArrowCat.singNerve n where
  app K := TypeCat.ofHom fun x i => (sigOne P).singNerveMap.app K (x (succS i))
  naturality K L θ := by
    ext x
    funext i
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) ((sigOne P).singNerveMap.naturality θ))
      (x (succS i))

/-- Its inverse `y ↦ (B_sing ε (y_{s - 1}))ₛ`. -/
def segalPsiInv (n : ℕ) :
    SSetPow (mayContPermCat P (Fin 2) 0).toContArrowCat.singNerve n ⟶
      piSSet {s : Fin (n + 1) // s ≠ 0} P.toContArrowCat.singNerve where
  app K := TypeCat.ofHom fun y s => (epsOne P).singNerveMap.app K (y (s.1.pred s.2))
  naturality K L θ := by
    ext y
    funext s
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) ((epsOne P).singNerveMap.naturality θ))
      (y (s.1.pred s.2))

theorem eps_sig_apply (K : SimplexCategoryᵒᵖ) (x : P.toContArrowCat.singNerve.obj K) :
    (epsOne P).singNerveMap.app K ((sigOne P).singNerveMap.app K x) = x :=
  congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (congrArg (fun f => NatTrans.app f K)
    (oneSingIso P).inv_hom_id)) x

theorem sig_eps_apply (K : SimplexCategoryᵒᵖ) (y : (mayContPermCat P (Fin 2) 0).toContArrowCat.singNerve.obj K) :
    (sigOne P).singNerveMap.app K ((epsOne P).singNerveMap.app K y) = y :=
  congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (congrArg (fun f => NatTrans.app f K)
    (oneSingIso P).hom_inv_id)) y

theorem isIso_segalPsi (n : ℕ) : IsIso (segalPsi P n) := by
  refine ⟨⟨segalPsiInv P n, ?_, ?_⟩⟩
  · ext K x
    funext s
    change (epsOne P).singNerveMap.app K ((sigOne P).singNerveMap.app K (x (succS (s.1.pred s.2)))) = x s
    rw [eps_sig_apply]
    exact congrArg x (Subtype.ext (Fin.succ_pred s.1 s.2))
  · ext K y
    funext i
    change (sigOne P).singNerveMap.app K ((epsOne P).singNerveMap.app K (y ((succS i).1.pred (succS i).2))) = y i
    rw [sig_eps_apply]
    exact congrArg y (Fin.pred_succ i)

/-- **The Segal map is `B_sing(P)` followed by an isomorphism.** -/
theorem segalMap_eq (n : ℕ) :
    (maySingGamma P).segalMap n =
      (restrictionCont P (Fin (n + 1)) 0).singNerveMap ≫ piSingMap P.toContArrowCat _ ≫ segalPsi P n := by
  ext K σ
  funext i
  change (arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.proj n i))).singNerveMap.app K σ =
    (sigOne P).singNerveMap.app K ((piProj P.toContArrowCat _ (succS i)).singNerveMap.app K
      ((restrictionCont P (Fin (n + 1)) 0).singNerveMap.app K σ))
  refine (sig_eps_apply P K _).symm.trans (congrArg (fun y => (sigOne P).singNerveMap.app K y) ?_)
  exact (singNerveMap_comp_apply _ _ K σ).symm.trans
    ((congrArg (fun Φ => (ContArrowFunctor.singNerveMap Φ).app K σ) (reindex_proj_eps P i)).trans
      (singNerveMap_comp_apply _ _ K σ))

/-- **`B_sing(P)` is a Kan–Quillen weak equivalence** (continuous section `J` and the based forward contraction). -/
theorem isWeak_restriction (A : Type) [DecidableEq A] [LinearOrder A] [Fintype A] (a₀ : A) :
    SSetW.IsWeakEquivalence (restrictionCont P A a₀).singNerveMap := by
  obtain ⟨h1, ⟨H⟩⟩ := mayProduct_singular P A a₀
  exact Principalization.isWeak_of_section _ _ h1
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.homotopic_of_homotopy H.h H.h₀ H.h₁).symm

/-- **The singular-nerve May Γ-space is special.** -/
theorem maySingGamma_isSpecial : (maySingGamma P).IsSpecial := fun n => by
  rw [segalMap_eq]
  have := isIso_segalPsi P n
  have := isIso_piSingMap (C := P.toContArrowCat) (ι := {s : Fin (n + 1) // s ≠ 0})
  exact (isWeak_restriction P (Fin (n + 1)) 0).comp
    (SSetW.isWeakEquivalence_of_isIso (piSingMap P.toContArrowCat _ ≫ segalPsi P n))

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
