module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorization
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectEvaluation
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightInnerFibration
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Components
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Properties of the equivalence-arrow path factorization

For `f : X → Y` of quasicategories and `P_f = X ×_{Y, e₀} EqArr(Y)`:

* `r : P_f → X` is a trivial Kan fibration (a pullback of `e₀`);
* `(r, p) : P_f → X × Y` is a pullback of `(e₀, e₁)`, so `p` is an inner fibration and `P_f` a
  quasicategory;
* there is a `J`-homotopy `i r ≃ 1` over `X` (lift `P_f × ∂Δ[1] ↪ P_f × Δ[1]`, then `P_f × Δ[1] ↪ P_f × J`,
  against `r`);
* if `f` is weak on every right mapping space, so is `p` (two-out-of-three along `e₀ H = f r`,
  `e₁ H = p`, with `Map^R` of `r, e₀, e₁` trivial Kan fibrations);
* if `h₂ f` is essentially surjective, `p` is surjective on vertices;
* the factorization is natural in strictly commuting squares.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace PfProps

open SSet FunComplex QCat EqArrPow StableAdams.GammaSpaceHomotopyTheory KQ OrdJoin SSet.modelCategoryQuillen

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)

/-! ### Pullback squares -/

/-- `P_f` is the pullback of `e₀` along `f`. -/
theorem isPullback_Pf : IsPullback (pH f) (pr f) (eqArrEval (X := Y) 0) f := by
  refine IsPullback.of_forall_isPullback_app fun U => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, fun z z' ⟨h₁, h₂⟩ => Subtype.ext (Prod.ext h₂ h₁), fun u x e => ?_⟩
  · ext z
    exact z.2.symm
  · exact ⟨⟨(x, u), e.symm⟩, rfl, rfl⟩

/-- **`r` lifts against every monomorphism.** -/
theorem pr_rlp_mono : (monomorphisms SSet.{u}).rlp (pr f) :=
  MorphismProperty.of_isPullback (P := (monomorphisms SSet.{u}).rlp) (isPullback_Pf f)
    (eval_rlp_monomorphisms Y 0)

/-- **`r` is a trivial Kan fibration.** -/
theorem pr_trivial : J.rlp (pr f) ∧ SSetW.IsWeakEquivalence (pr f) := trivialFibration_of_rlp_mono _ (pr_rlp_mono f)

/-- `(r, p) : P_f → X × Y`. -/
noncomputable def rp : Pf f ⟶ X ⊗ Y := lift (pr f) (pp f)

/-- `(r, p)` is the pullback of `(e₀, e₁)` along `f × 1`. -/
theorem isPullback_rp : IsPullback (pH f) (rp f) ((EqArr (X := Y)).ι ≫ ends Y) (f ▷ Y) := by
  refine IsPullback.of_forall_isPullback_app fun U => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, fun z z' ⟨h₁, h₂⟩ => ?_, fun u xy e => ?_⟩
  · ext z
    change ((eval Y 0).app U z.1.2.1, (eval Y 1).app U z.1.2.1) = (f.app U z.1.1, (eval Y 1).app U z.1.2.1)
    rw [z.2]; rfl
  · have h₃ := congrArg Prod.fst h₂
    exact Subtype.ext (Prod.ext h₃ h₁)
  · have e₀ := congrArg Prod.fst e
    have e₁ := congrArg Prod.snd e
    refine ⟨⟨(xy.1, u), e₀.symm⟩, rfl, ?_⟩
    exact Prod.ext rfl e₁

/-- The projection `X × Y → Y` is an inner fibration for a quasicategory `X`. -/
lemma snd_innerFibration : InnerFibration (snd X Y) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  constructor
  intro a b sq
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn (a ≫ fst _ _)
  refine ⟨⟨⟨lift σ b, ?_, lift_snd _ _⟩⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← hσ]
  · rw [Category.assoc, lift_snd, sq.w]

/-- **`p` is an inner fibration.** -/
theorem pp_innerFibration : InnerFibration (pp f) := by
  have h₁ : InnerFibration ((EqArr (X := Y)).ι ≫ ends Y) := eqArr_ends_innerFibration Y
  have h₂ : innerFibrations (rp f) :=
    MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_rp f) (mem_innerFibrations _)
  have h₃ : innerFibrations (snd X Y) := (snd_innerFibration (X := X) (Y := Y)).mem
  have : innerFibrations (rp f ≫ snd X Y) := innerFibrations.comp_mem _ _ h₂ h₃
  rw [show rp f ≫ snd X Y = pp f from lift_snd _ _] at this
  exact ⟨this⟩

/-- **`P_f` is a quasicategory.** -/
theorem Pf_quasicategory : Quasicategory (Pf f) := by
  have := pp_innerFibration f
  exact quasicategory_of_innerFibration (pp f)

/-! ### The `J`-homotopy `i r ≃ 1` over `X` -/

lemma ΔJ_vertex (Z : SSet.{u}) (i : Fin 2) :
    (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm i : (Δ[1] : SSet.{u}) _⦋0⦌) : Z ⟶ Δ[1]) ≫ Core.ΔJ =
      SSet.const (jVertex i) := by
  rw [SSet.const_comp]
  exact congrArg _ (ComposableArrows.ext₀ rfl)

lemma mono_whiskerLeft (A : SSet.{u}) {B C : SSet.{u}} (g : B ⟶ C) [Mono g] : Mono (A ◁ g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  have hg : Function.Injective (g.app U) := (mono_iff_injective _).1 (inferInstance : Mono (g.app U))
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ (hg h₂)

/-- **A `J`-homotopy from `i r` to the identity over `X`.** -/
theorem jHomotopy_ir :
    ∃ K : JHomotopy (pr f ≫ pi f) (𝟙 (Pf f)), K.H ≫ pr f = fst _ _ ≫ pr f := by
  have hr := pr_rlp_mono f
  -- the `Δ[1]`-homotopy
  have w₁ : StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc (pr f ≫ pi f) (𝟙 _) ≫ pr f =
      (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdry (Pf f)).ι ≫ fst _ _ ≫ pr f := by
    ext U z
    change (pr f).app U ((StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc (pr f ≫ pi f) (𝟙 _)).app U z) = (pr f).app U z.1.1
    rw [StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc_app]
    split_ifs <;> rfl
  have : HasLiftingProperty (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdry (Pf f)).ι (pr f) :=
    hr _ (monomorphisms.infer_property _)
  let sq₁ : CommSq (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc (pr f ≫ pi f) (𝟙 _)) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdry (Pf f)).ι
    (pr f) (fst _ _ ≫ pr f) := ⟨w₁⟩
  obtain ⟨e₀, e₁⟩ := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc_ι _ _ sq₁.lift sq₁.fac_left
  -- extension along `Δ[1] ↪ J`
  have := mono_whiskerLeft (Pf f) Core.ΔJ.{u}
  have : HasLiftingProperty (Pf f ◁ Core.ΔJ.{u}) (pr f) := hr _ (monomorphisms.infer_property _)
  let sq₂ : CommSq sq₁.lift (Pf f ◁ Core.ΔJ.{u}) (pr f) (fst _ _ ≫ pr f) :=
    ⟨by rw [sq₁.fac_right, whiskerLeft_fst_assoc]⟩
  have hv : ∀ i : Fin 2, lift (𝟙 (Pf f)) (SSet.const (jVertex i)) =
      lift (𝟙 (Pf f)) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫
        (Pf f ◁ Core.ΔJ.{u}) := by
    intro i
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, ΔJ_vertex]
  refine ⟨⟨sq₂.lift, ?_, ?_⟩, sq₂.fac_right⟩
  · rw [hv 0, Category.assoc, sq₂.fac_left]; exact e₀
  · rw [hv 1, Category.assoc, sq₂.fac_left]; exact e₁

/-! ### Right mapping spaces -/

omit [X.Quasicategory] [Y.Quasicategory] in
lemma innerFibration_of_rlp_mono {E B : SSet.{u}} (q : E ⟶ B) (hq : (monomorphisms SSet.{u}).rlp q) :
    InnerFibration q :=
  ⟨fun _ _ i hi => hq i (by obtain ⟨_, _⟩ := hi; exact monomorphisms.infer_property _)⟩

omit [X.Quasicategory] [Y.Quasicategory] in
/-- `Map^R` is functorial in composites. -/
lemma mapR_comp {E B C : SSet.{u}} (p : E ⟶ B) (q : B ⟶ C) (x y : E _⦋0⦌) :
    mapR (p ≫ q) x y = mapR p x y ≫ mapR q (p.app _ x) (p.app _ y) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun g => Subtype.ext (Subtype.ext ?_))
  change ((mapR (p ≫ q) x y).app U g).1.1 = ((mapR q _ _).app U ((mapR p x y).app U g)).1.1
  rw [mapR_val, mapR_val, mapR_val, Category.assoc]

omit [X.Quasicategory] [Y.Quasicategory] in
lemma mapR_weak_congr {E B : SSet.{u}} {p q : E ⟶ B} (h : p = q) (x y : E _⦋0⦌) :
    SSetW.IsWeakEquivalence (mapR p x y) ↔ SSetW.IsWeakEquivalence (mapR q x y) := by
  subst h; rfl

omit [X.Quasicategory] in
/-- `Map^R` of a map lifting against all monomorphisms is a trivial Kan fibration, hence weak. -/
lemma mapR_weak_of_rlp_mono {E : SSet.{u}} [E.Quasicategory] (q : E ⟶ Y) (hq : (monomorphisms SSet.{u}).rlp q)
    (x y : E _⦋0⦌) : SSetW.IsWeakEquivalence (mapR q x y) := by
  have := innerFibration_of_rlp_mono q hq
  have hb : ∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι q := fun n => hq _ (monomorphisms.infer_property _)
  have h := (inner_fibration_right_mapping_lifting q x y).2.2.2 hb
  refine (trivialFibration_of_rlp_mono _ ?_).2
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact h n

/-- **If `f` is weak on every right mapping space, so is `p`.** -/
theorem pp_mapR_weak (hf : ∀ a b : X _⦋0⦌, SSetW.IsWeakEquivalence (mapR f a b)) (a b : (Pf f) _⦋0⦌) :
    letI := Pf_quasicategory f
    SSetW.IsWeakEquivalence (mapR (pp f) a b) := by
  letI := Pf_quasicategory f
  have hr : SSetW.IsWeakEquivalence (mapR (pr f) a b) := by
    have := innerFibration_of_rlp_mono _ (pr_rlp_mono f)
    have hb : ∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι (pr f) := fun n => pr_rlp_mono f _ (monomorphisms.infer_property _)
    have h := (inner_fibration_right_mapping_lifting (pr f) a b).2.2.2 hb
    refine (trivialFibration_of_rlp_mono _ ?_).2
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact h n
  have he₀ := mapR_weak_of_rlp_mono _ (eval_rlp_monomorphisms Y 0) ((pH f).app _ a) ((pH f).app _ b)
  have he₁ := mapR_weak_of_rlp_mono _ (eval_rlp_monomorphisms Y 1) ((pH f).app _ a) ((pH f).app _ b)
  have h₁ : SSetW.IsWeakEquivalence (mapR (pr f ≫ f) a b) := by
    rw [mapR_comp]; exact hr.comp (hf _ _)
  rw [← mapR_weak_congr (identities f).2.2.1, mapR_comp] at h₁
  have hH := SSetW.IsWeakEquivalence.of_comp_left he₀ h₁
  change SSetW.IsWeakEquivalence (mapR (pH f ≫ eqArrEval 1) a b)
  rw [mapR_comp]
  exact hH.comp he₁

/-! ### Vertex surjectivity -/

omit [X.Quasicategory] [Y.Quasicategory] in
lemma map_const_δ {Z : SSet.{u}} (e : Z _⦋1⦌) (i : Fin 2) :
    Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e = Z.δ (1 - i) e := by
  change _ = Z.map (SimplexCategory.δ (1 - i)).op e
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ i = SimplexCategory.δ (1 - i) := by
    ext k : 3
    fin_cases i <;> fin_cases k <;> decide
  rw [h]

/-- **Essential surjectivity of `h₂ f` gives vertex surjectivity of `p`.** -/
theorem pp_surjective (hes : ∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌,
      Nonempty ((Truncated.HomotopyCategory₂.mk (f.app _ x) : h2 Y) ≅ Truncated.HomotopyCategory₂.mk y))
    (y : Y _⦋0⦌) : ∃ z : (Pf f) _⦋0⦌, (pp f).app _ z = y := by
  obtain ⟨x, ⟨φ⟩⟩ := hes y
  obtain ⟨u, hu⟩ := cls_surjective φ.hom
  have hue : IsEquivEdge u := by change IsIso (cls u); rw [hu]; infer_instance
  let P : (pathObj Y) _⦋0⦌ := fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ yonedaEquiv.symm u.edge
  have hP : vertexEdgeSimplex P = u.edge := by
    change yonedaEquiv (edgeSec ≫ fst _ _ ≫ yonedaEquiv.symm u.edge) = u.edge
    rw [← Category.assoc, edgeSec, lift_fst, Category.id_comp, Equiv.apply_symm_apply]
  have hev : ∀ i : Fin 2, (eval Y i).app _ P = Y.δ (1 - i) u.edge := by
    intro i
    rw [FunComplex.eval_app]
    change yonedaEquiv ((vertexSection i ⦋0⦌ ≫ fst _ _) ≫ yonedaEquiv.symm u.edge) = _
    rw [vertexSection, lift_fst, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply, map_const_δ]
  have hmem : P ∈ (EqArr (X := Y)).obj (op ⦋0⦌) := by
    intro k
    have hk : vertexOf P k = P := by
      unfold vertexOf
      rw [show SimplexCategory.const ⦋0⦌ (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop k = 𝟙 _ from by
        ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]
    rw [hk]
    exact (isEquivEdge_congr u (SSet.Edge.mk' (vertexEdgeSimplex P)) hP.symm).1 hue
  refine ⟨⟨(x, ⟨P, hmem⟩), ?_⟩, ?_⟩
  · change f.app _ x = (eval Y 0).app _ P
    rw [hev 0]; exact u.src_eq.symm
  · change (eval Y 1).app _ P = y
    rw [hev 1]; exact u.tgt_eq

/-! ### Naturality -/

variable {X' Y' : SSet.{u}} [X'.Quasicategory] [Y'.Quasicategory] (f' : X' ⟶ Y') (α : X ⟶ X') (β : Y ⟶ Y')

/-- The induced map `P_f → P_{f'}` of a strictly commuting square. -/
noncomputable def PfMap (hsq : f ≫ β = α ≫ f') : Pf f ⟶ Pf f' where
  app U := ↾fun z => ⟨(α.app U z.1.1, (eqArrMap β).app U z.1.2), by
    change f'.app U (α.app U z.1.1) = (eval Y' 0).app U (pathPost Y β |>.app U z.1.2.1)
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hsq, NatTrans.comp_app, ConcreteCategory.comp_apply]
    change β.app U (f.app U z.1.1) = (eval Y' 0).app U (z.1.2.1 ≫ β)
    rw [z.2]
    rfl⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext
    (NatTrans.naturality_apply α θ z.1.1) (NatTrans.naturality_apply (eqArrMap β) θ z.1.2))

theorem PfMap_natural (hsq : f ≫ β = α ≫ f') :
    PfMap f f' α β hsq ≫ pr f' = pr f ≫ α ∧ PfMap f f' α β hsq ≫ pH f' = pH f ≫ eqArrMap β ∧
      PfMap f f' α β hsq ≫ pp f' = pp f ≫ β ∧ pi f ≫ PfMap f f' α β hsq = α ≫ pi f' := by
  refine ⟨rfl, by ext U z; rfl, ?_, ?_⟩
  · ext U z
    let h : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ Y := z.1.2.1
    change yonedaEquiv (vertexSection 1 U.unop ≫ (h ≫ β)) = β.app _ (yonedaEquiv (vertexSection 1 U.unop ≫ h))
    rw [← Category.assoc]
    rfl
  ext U x
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change constPath (f.app U x) ≫ β = constPath (f'.app U (α.app U x))
  rw [constPath, constPath, Category.assoc, SSet.yonedaEquiv_symm_comp]
  congr 2
  exact congrArg (fun F => F.app U x) hsq

end PfProps

open PfProps QCat SSet StableAdams.GammaSpaceHomotopyTheory in
/-- **Properties of the equivalence-arrow path factorization** (assembled). -/
theorem equivalence_arrow_path_factorization_properties {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) :
    ((MorphismProperty.monomorphisms SSet.{u}).rlp (pr f) ∧ modelCategoryQuillen.J.rlp (pr f) ∧
      SSetW.IsWeakEquivalence (pr f)) ∧
    InnerFibration (pp f) ∧ Quasicategory (Pf f) ∧
    (∃ K : JHomotopy (pr f ≫ pi f) (𝟙 (Pf f)), K.H ≫ pr f = fst _ _ ≫ pr f) ∧
    ((∀ a b : X _⦋0⦌, SSetW.IsWeakEquivalence (OrdJoin.mapR f a b)) →
      letI := Pf_quasicategory f
      ∀ a b : (Pf f) _⦋0⦌, SSetW.IsWeakEquivalence (OrdJoin.mapR (pp f) a b)) ∧
    ((∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌,
        Nonempty ((Truncated.HomotopyCategory₂.mk (f.app _ x) : h2 Y) ≅ Truncated.HomotopyCategory₂.mk y)) →
      ∀ y : Y _⦋0⦌, ∃ z : (Pf f) _⦋0⦌, (pp f).app _ z = y) ∧
    (∀ {X' Y' : SSet.{u}} [X'.Quasicategory] [Y'.Quasicategory] (f' : X' ⟶ Y') (α : X ⟶ X') (β : Y ⟶ Y')
      (hsq : f ≫ β = α ≫ f'),
      PfMap f f' α β hsq ≫ pr f' = pr f ≫ α ∧ PfMap f f' α β hsq ≫ pH f' = pH f ≫ eqArrMap β ∧
      PfMap f f' α β hsq ≫ pp f' = pp f ≫ β ∧ pi f ≫ PfMap f f' α β hsq = α ≫ pi f') :=
  ⟨⟨pr_rlp_mono f, pr_trivial f⟩, pp_innerFibration f, Pf_quasicategory f, jHomotopy_ir f,
    fun hf => pp_mapR_weak f hf, pp_surjective f, fun f' α β hsq => PfMap_natural f f' α β hsq⟩

end StableAdams.SectionedFibrationClassification
