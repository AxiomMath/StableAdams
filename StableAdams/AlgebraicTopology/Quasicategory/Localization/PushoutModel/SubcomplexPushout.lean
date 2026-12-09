module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.Subcomplex
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Attachment
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `L' = N W ⊔_{∐ Δ[1]} ∐ J`

For `X : Cat.{u, u}` and `W` multiplicative, with `L' = LW X W ⊆ K_W`:

* `kIn_injective`, `kIn_mono`: `N C ⟶ K_W` is a monomorphism (pushout of the mono `∐ ΔJ`);
* `kIn_mem_LW`: a simplex of `N C` whose image lies in `L'` comes from `N W`;
* `wAtt0`, `jL`, **`lw_pushout0`**: `L'` is the pushout `N W ⊔_{∐_w Δ[1]} ∐_w J`, indexed by the
  same set `WIdx X W` of `W`-edges as `K_W`.

Generic: `types_inl_eq_inl` (equal images of the left leg of a pushout of types along a mono),
`yonedaEquiv_symm_app`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TotalMarkingReduction

open StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core

/-- Equal images of the left leg of a pushout of types along a monomorphism. -/
lemma types_inl_eq_inl {S X₁ X₂ : Type u} {f : S ⟶ X₁} {g : S ⟶ X₂} {c : PushoutCocone f g}
    (hc : IsColimit c) [hf : Mono f] {x y : X₁} (h : c.inl x = c.inl y) :
    x = y ∨ ∃ x₀ y₀, g x₀ = g y₀ ∧ x = f x₀ ∧ y = f y₀ := by
  have e := IsColimit.comp_coconePointUniqueUpToIso_hom hc (Types.Pushout.isColimitCocone f g)
    WalkingSpan.left
  have h2 := congrArg (IsColimit.coconePointUniqueUpToIso hc
    (Types.Pushout.isColimitCocone f g)).hom h
  have hx := congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : X₁ → _)) e) x
  have hy := congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : X₁ → _)) e) y
  simp only [types_comp_apply] at hx hy
  change (IsColimit.coconePointUniqueUpToIso hc (Types.Pushout.isColimitCocone f g)).hom
    (c.inl x) = _ at hx
  rw [hx] at h2
  change (IsColimit.coconePointUniqueUpToIso hc (Types.Pushout.isColimitCocone f g)).hom
    (c.inl y) = _ at hy
  rw [hy] at h2
  have h3 := (Types.Pushout.quot_mk_eq_iff f g (Sum.inl x) (Sum.inl y)).1 h2
  rw [Types.Pushout.inl_rel'_inl_iff] at h3
  rcases h3 with h3 | ⟨x₀, y₀, hg, rfl, rfl⟩
  · exact Or.inl h3
  · exact Or.inr ⟨x₀, y₀, hg, rfl, rfl⟩
variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

omit [W.IsMultiplicative] in
lemma kIn_injective (n : SimplexCategoryᵒᵖ) : Function.Injective ((kIn X W).app n) := by
  have hpo := (IsPushout.of_hasPushout (wAtt X W) (wJ X W)).map ((evaluation _ _).obj n)
  have : Mono ((wJ X W).app n) := (NatTrans.mono_iff_mono_app _).1 (by unfold wJ; infer_instance) n
  exact Types.pushoutCocone_inr_injective_of_isColimit hpo.flip.isColimit
    ((mono_iff_injective _).1 this)

lemma yonedaEquiv_symm_app {A B : SSet.{u}} (g : A ⟶ B) {m : ℕ} (v : A _⦋m⦌) :
    SSet.yonedaEquiv.symm (g.app _ v) = SSet.yonedaEquiv.symm v ≫ g := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma wAtt_mem (n : SimplexCategoryᵒᵖ) (s : (∐ fun _ : WIdx X W => (Δ[1] : SSet.{u})).obj n) :
    ∃ z, (iW X W).app n z = (wAtt X W).app n s := by
  have hc := isColimitOfPreserves ((evaluation _ _).obj n)
    (colimit.isColimit (Discrete.functor fun _ : WIdx X W => (Δ[1] : SSet.{u})))
  obtain ⟨⟨j⟩, t, rfl⟩ := Types.jointly_surjective_of_isColimit hc s
  have e1 : (wAtt X W).app n (((colimit.ι (Discrete.functor fun _ : WIdx X W => (Δ[1] : SSet.{u}))
      ⟨j⟩)).app n t) = (wE j).app n t := by
    change (Sigma.ι (fun _ : WIdx X W => (Δ[1] : SSet.{u})) j ≫ wAtt X W).app n t = _
    rw [wAtt, Sigma.ι_desc]
  refine ⟨(SSet.yonedaEquiv.symm (wW j)).app n t, ?_⟩
  change _ = (wAtt X W).app n (((colimit.ι (Discrete.functor fun _ : WIdx X W => (Δ[1] : SSet.{u}))
      ⟨j⟩)).app n t)
  rw [e1, wE, ← iW_wW j, yonedaEquiv_symm_app]
  rfl

lemma kIn_mem_LW {n : SimplexCategoryᵒᵖ} (x : (nerve X).obj n)
    (hx : (kIn X W).app n x ∈ (LW X W).obj n) : ∃ z, (iW X W).app n z = x := by
  rcases hx with ⟨z, hz⟩ | ⟨w, y, hy⟩
  · exact ⟨z, kIn_injective X W n hz⟩
  · have hpo := (IsPushout.of_hasPushout (wAtt X W) (wJ X W)).map ((evaluation _ _).obj n)
    have hm : Mono ((wJ X W).app n) := (NatTrans.mono_iff_mono_app _).1 (by unfold wJ; infer_instance) n
    have := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hpo.flip.isColimit
      ((mono_iff_injective _).1 hm) ((Sigma.ι (fun _ : WIdx X W => J.{u}) w).app n y) x).1 hy
    obtain ⟨s, -, hs⟩ := this
    obtain ⟨z, hz⟩ := wAtt_mem X W n s
    exact ⟨z, hz.trans hs⟩

/-- The attaching map `∐_w Δ[1] ⟶ N W`. -/
def wAtt0 : (∐ fun _ : WIdx X W => (Δ[1] : SSet.{u})) ⟶ nerve (WC X W) :=
  Sigma.desc fun w => SSet.yonedaEquiv.symm (wW w)

lemma wAtt0_iW : wAtt0 X W ≫ iW X W = wAtt X W := by
  apply Sigma.hom_ext; intro w
  rw [wAtt0, ← Category.assoc, Sigma.ι_desc, wAtt, Sigma.ι_desc, wE, ← iW_wW w,
    yonedaEquiv_symm_app]

/-- `∐_w J ⟶ L'`. -/
def jL : (∐ fun _ : WIdx X W => J.{u}) ⟶ (LW X W : SSet.{u}) :=
  SSet.Subcomplex.lift (pushout.inr (wAtt X W) (wJ X W)) (by
    rintro n _ ⟨y, rfl⟩
    have hc := isColimitOfPreserves ((evaluation _ _).obj n)
      (colimit.isColimit (Discrete.functor fun _ : WIdx X W => J.{u}))
    obtain ⟨⟨w⟩, z, rfl⟩ := Types.jointly_surjective_of_isColimit hc y
    obtain ⟨k⟩ := n
    exact Or.inr ⟨w, z, rfl⟩)

lemma jL_iL : jL X W ≫ iL X W = pushout.inr (wAtt X W) (wJ X W) := rfl

instance kIn_mono : Mono (kIn X W) :=
  (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 (kIn_injective X W n)

instance liftW_mono : Mono (liftW X W) := by
  have : Mono (liftW X W ≫ iL X W) := by rw [liftW_iL]; infer_instance
  exact mono_of_mono _ (iL X W)

/-- **`L' = N W ⊔_{∐ Δ[1]} ∐ J`.** -/
theorem lw_pushout0 : IsPushout (wAtt0 X W) (wJ X W) (liftW X W) (jL X W) := by
  have hw : wAtt0 X W ≫ liftW X W = wJ X W ≫ jL X W := by
    rw [← cancel_mono (iL X W), Category.assoc, liftW_iL, ← Category.assoc, wAtt0_iW,
      Category.assoc, jL_iL]
    exact pushout.condition
  refine StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization.isPushout_of_app hw fun n => ?_
  have hmJ : Mono ((wJ X W).app n) :=
    (NatTrans.mono_iff_mono_app _).1 (by unfold wJ; infer_instance) n
  have hpo := (IsPushout.of_hasPushout (wAtt X W) (wJ X W)).map ((evaluation _ _).obj n)
  have hiW : Function.Injective ((iW X W).app n) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (iW_mono X W) n)
  have hmono : Mono ((liftW X W).app n) := (NatTrans.mono_iff_mono_app _).1 inferInstance n
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨congrArg (fun f => f.app n) hw, ?_, ?_⟩
    · rintro a b ⟨-, h⟩
      exact (mono_iff_injective _).1 hmJ h
    · intro x y hxy
      have h1 : (pushout.inr (wAtt X W) (wJ X W)).app n y =
          (pushout.inl (wAtt X W) (wJ X W)).app n ((iW X W).app n x) := by
        have := congrArg Subtype.val hxy
        exact this.symm
      obtain ⟨s, hs1, hs2⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hpo.flip.isColimit
        ((mono_iff_injective _).1 hmJ) y ((iW X W).app n x)).1 h1
      refine ⟨s, hiW ?_, hs1⟩
      rw [← hs2]
      exact congrArg (fun f => f.app n s) (wAtt0_iW X W)
  · apply Set.eq_univ_of_forall
    rintro ⟨v, hv⟩
    obtain ⟨k⟩ := n
    induction k using SimplexCategory.rec with | _ m => ?_
    rcases hv with ⟨x, hx⟩ | ⟨w, y, hy⟩
    · exact Or.inl ⟨x, Subtype.ext hx⟩
    · exact Or.inr ⟨(Sigma.ι (fun _ : WIdx X W => J.{u}) w).app _ y, Subtype.ext hy⟩
  · intro y y' hy hy' h
    have h1 : (pushout.inr (wAtt X W) (wJ X W)).app n y =
        (pushout.inr (wAtt X W) (wJ X W)).app n y' := congrArg Subtype.val h
    rcases types_inl_eq_inl (hf := hmJ) hpo.flip.isColimit h1 with h2 | ⟨x₀, y₀, -, rfl, -⟩
    · exact h2
    · exact (hy ⟨x₀, rfl⟩).elim

end StableAdams.GammaSpaceHomotopyTheory.TotalMarkingReduction
