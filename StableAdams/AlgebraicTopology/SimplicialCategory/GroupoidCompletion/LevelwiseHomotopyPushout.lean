module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.HomotopyPushout
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Attachment
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.Rigidification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy pushout of classifying spaces from fixed-degree homotopy pushouts

Pushouts of bisimplicial sets are computed levelwise, and both the diagonal and the evaluation of
the flip at an inner degree preserve them (`bis_isPushout_app`, `diag_isPushout`,
`flip_isPushout`). Hence:

* `weak_desc_of_isPushout`: for a pushout square `P` the canonical map `pushout f g ⟶ D` is weak
  iff a given map `P ⟶ D` compatible with the legs is;
* **`hpo_of_levelwise`**: the hypothesis `hpo` of `star_of_hpo` (the canonical map from
  the pushout of the classifying spaces `B 𝔖 N W ⊔_{B 𝔖 ∐Δ[1]} B 𝔖 ∐J ⟶ B 𝔖 L'` is weak) follows
  from its fixed-degree form: for every inner degree `q`, the canonical map from the pushout of
  the nerves `N(𝔖 N W)_q ⊔_{N(𝔖 ∐Δ[1])_q} N(𝔖 ∐J)_q ⟶ N(𝔖 L')_q` is weak (diagonal invariance,
  inner levelwise);
* **`star_of_levelwise`**: (⋆) from that fixed-degree homotopy pushout and the weak monomorphism
  `B 𝔖 wJ`.

The fixed-degree hypothesis is a statement about a commutative square of nerves (homotopy
cocartesian), never a claim that a fixed-degree map of nerves or homs between the two
localizations is weak.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

section Generic

variable {A B C D : BisSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D}

/-- **Pushouts of bisimplicial sets are levelwise.** -/
lemma bis_isPushout_app (H : IsPushout f g h k) (n m : SimplexCategoryᵒᵖ) :
    IsPushout ((f.app n).app m) ((g.app n).app m) ((h.app n).app m) ((k.app n).app m) :=
  (H.map ((evaluation _ _).obj n)).map ((evaluation _ _).obj m)

/-- **The diagonal preserves pushouts.** -/
lemma diag_isPushout (H : IsPushout f g h k) :
    IsPushout (diag.map f) (diag.map g) (diag.map h) (diag.map k) :=
  ContractibleTotalLocalization.isPushout_of_app (by rw [← Functor.map_comp, ← Functor.map_comp, H.w])
    fun m => bis_isPushout_app H m m

/-- **The inner evaluations preserve pushouts.** -/
lemma flip_isPushout (H : IsPushout f g h k) (n : SimplexCategoryᵒᵖ) :
    IsPushout (((flipFunctor _ _ _).map f).app n) (((flipFunctor _ _ _).map g).app n)
      (((flipFunctor _ _ _).map h).app n) (((flipFunctor _ _ _).map k).app n) :=
  ContractibleTotalLocalization.isPushout_of_app
    (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      H.w]) fun m => bis_isPushout_app H m n

end Generic

/-- **Comparison with the canonical pushout.** -/
lemma weak_desc_of_isPushout {A B C P D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ P}
    {inr : C ⟶ P} (H : IsPushout f g inl inr) (φ : P ⟶ D) {h : B ⟶ D} {k : C ⟶ D}
    (w : f ≫ h = g ≫ k) (hl : inl ≫ φ = h) (hr : inr ≫ φ = k) :
    SSetW.IsWeakEquivalence (pushout.desc h k w) ↔ SSetW.IsWeakEquivalence φ := by
  have e : pushout.desc h k w = H.isoPushout.inv ≫ φ := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc, H.inl_isoPushout_inv_assoc, hl]
    · rw [pushout.inr_desc, H.inr_isoPushout_inv_assoc, hr]
  rw [e]
  constructor
  · intro hw
    have : φ = H.isoPushout.hom ≫ H.isoPushout.inv ≫ φ := by simp
    rw [this]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp hw
  · intro hw
    exact (SSetW.isWeakEquivalence_of_isIso _).comp hw

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- The bisimplicial square `N(𝔖 wAtt0) ≫ N(𝔖 liftW) = N(𝔖 wJ) ≫ N(𝔖 jL)`. -/
lemma bisq_w : nerveMapB (rigS (TotalMarkingReduction.wAtt0 X W)) ≫ nerveMapB (rigS (liftW X W)) =
    nerveMapB (rigS (wJ X W)) ≫ nerveMapB (rigS (TotalMarkingReduction.jL X W)) := by
  rw [← nerveMapB_comp, ← nerveMapB_comp, ← TotalMarkingReduction.rigS_comp, ← TotalMarkingReduction.rigS_comp,
    (TotalMarkingReduction.lw_pushout0 X W).w]

/-- The fixed-degree square of nerves. -/
lemma nsq_w (q : ℕ) :
    nerveMap (degFun (rigS (TotalMarkingReduction.wAtt0 X W)) q) ≫ nerveMap (degFun (rigS (liftW X W)) q) =
      nerveMap (degFun (rigS (wJ X W)) q) ≫ nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q) :=
  congrArg (fun φ => ((flipFunctor _ _ _).map φ).app (op ⦋q⦌)) (bisq_w X W)

/-- **The homotopy pushout of classifying spaces from the fixed-degree homotopy pushouts.** -/
theorem hpo_of_levelwise
    (hq : ∀ q : ℕ, SSetW.IsWeakEquivalence
      (pushout.desc (nerveMap (degFun (rigS (liftW X W)) q))
        (nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q)) (nsq_w X W q))) :
    SSetW.IsWeakEquivalence
      (pushout.desc (bS (liftW X W)) (bS (TotalMarkingReduction.jL X W)) (bsq_w X W)) := by
  let H0 := IsPushout.of_hasPushout (nerveMapB (rigS (TotalMarkingReduction.wAtt0 X W)))
    (nerveMapB (rigS (wJ X W)))
  let φ := pushout.desc (nerveMapB (rigS (liftW X W))) (nerveMapB (rigS (TotalMarkingReduction.jL X W)))
    (bisq_w X W)
  have hφ : SSetW.IsWeakEquivalence (diag.map φ) := by
    refine Diagonal.diag_weakEquivalence_of_levelwise_inner φ fun n => ?_
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = op ⦋q⦌ := ⟨n.unop.len, rfl⟩
    refine (weak_desc_of_isPushout (flip_isPushout H0 (op ⦋q⦌)) _ (nsq_w X W q) ?_ ?_).1 (hq q)
    · exact congrArg (fun ψ => ((flipFunctor _ _ _).map ψ).app (op ⦋q⦌))
        (pushout.inl_desc (nerveMapB (rigS (liftW X W))) (nerveMapB (rigS (TotalMarkingReduction.jL X W)))
          (bisq_w X W))
    · exact congrArg (fun ψ => ((flipFunctor _ _ _).map ψ).app (op ⦋q⦌))
        (pushout.inr_desc (nerveMapB (rigS (liftW X W))) (nerveMapB (rigS (TotalMarkingReduction.jL X W)))
          (bisq_w X W))
  refine (weak_desc_of_isPushout (diag_isPushout H0) (diag.map φ) (bsq_w X W) ?_ ?_).2 hφ
  · rw [← Functor.map_comp, pushout.inl_desc]
  · rw [← Functor.map_comp, pushout.inr_desc]

/-- **(⋆) from the fixed-degree homotopy pushouts and the weak monomorphism `B 𝔖 wJ`.** -/
theorem star_of_levelwise [Mono (bS (wJ X W))]
    (hJ : SSetW.IsWeakEquivalence (bS (wJ X W)))
    (hq : ∀ q : ℕ, SSetW.IsWeakEquivalence
      (pushout.desc (nerveMap (degFun (rigS (liftW X W)) q))
        (nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q)) (nsq_w X W q)))
    (a b : SCatM (TotalMarkingReduction.tot (nerve (WC X W)))) :
    SSetW.IsWeakEquivalence ((TotalMarkingReduction.tLiftW X W).map a b) :=
  star_of_hpo X W hJ (hpo_of_levelwise X W hq) a b

end StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
