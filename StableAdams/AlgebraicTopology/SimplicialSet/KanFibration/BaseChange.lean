module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of weak equivalences along Kan fibrations

* `fibrations_baseChange_weakEquivalence`: for Kan fibrations `u : U ⟶ C`,
  `v : V ⟶ C` and a weak equivalence `f : U ⟶ V` over `C`, the induced map
  `pullback u g ⟶ pullback v g` is a weak equivalence for every `g : C' ⟶ C`.
* `kan_baseChange_weakEquivalence`: for a weak
  equivalence `f : X ⟶ Y` between Kan complexes and a Kan fibration `p : E ⟶ Y`, the projection
  `pullback.fst p f : E ×_Y X ⟶ E` is a weak equivalence.
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory Simplicial Opposite HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

/-! ### Generalities -/

/-- The map `W ×_C C' ⟶ U ×_C C'` induced by `r : W ⟶ U` over `C`. -/
noncomputable def bcMap {W U C C' : SSet.{u}} (r : W ⟶ U) (u : U ⟶ C) (w : W ⟶ C)
    (hw : r ≫ u = w) (g : C' ⟶ C) : pullback w g ⟶ pullback u g :=
  pullback.map w g u g r (𝟙 C') (𝟙 C) (by rw [Category.comp_id, hw])
    (by rw [Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
lemma bcMap_fst {W U C C' : SSet.{u}} (r : W ⟶ U) (u : U ⟶ C) (w : W ⟶ C)
    (hw : r ≫ u = w) (g : C' ⟶ C) : bcMap r u w hw g ≫ pullback.fst u g = pullback.fst w g ≫ r :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma bcMap_snd {W U C C' : SSet.{u}} (r : W ⟶ U) (u : U ⟶ C) (w : W ⟶ C)
    (hw : r ≫ u = w) (g : C' ⟶ C) : bcMap r u w hw g ≫ pullback.snd u g = pullback.snd w g := by
  rw [bcMap, pullback.lift_snd, Category.comp_id]

/-- Base change of `r` along the pullback of `u`. -/
lemma isPullback_bcMap {W U C C' : SSet.{u}} (r : W ⟶ U) (u : U ⟶ C) (w : W ⟶ C)
    (hw : r ≫ u = w) (g : C' ⟶ C) :
    IsPullback (pullback.fst w g) (bcMap r u w hw g) r (pullback.fst u g) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd u g) (v₂₂ := u) (h₃₁ := g) ?_ (by simp)
    (IsPullback.of_hasPullback u g)
  have e : bcMap r u w hw g ≫ pullback.snd u g = pullback.snd w g := by simp
  rw [e, hw]
  exact IsPullback.of_hasPullback w g

lemma rlp_I_bcMap {W U C C' : SSet.{u}} (r : W ⟶ U) (hr : I.rlp r) (u : U ⟶ C) (w : W ⟶ C)
    (hw : r ≫ u = w) (g : C' ⟶ C) : I.rlp (bcMap r u w hw g) :=
  I.rlp.of_isPullback (isPullback_bcMap r u w hw g) hr

@[reassoc (attr := simp)]
lemma bcMap_comp {W W' U C C' : SSet.{u}} (r : W ⟶ W') (r' : W' ⟶ U) (u : U ⟶ C) (w' : W' ⟶ C)
    (w : W ⟶ C) (hw : r ≫ w' = w) (hw' : r' ≫ u = w') (g : C' ⟶ C) :
    bcMap r w' w hw g ≫ bcMap r' u w' hw' g = bcMap (r ≫ r') u w (by simp [hw', hw]) g := by
  apply pullback.hom_ext <;> simp

lemma rlp_J_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : J.rlp f) (hg : J.rlp g) :
    J.rlp (f ≫ g) := J.rlp.comp_mem _ _ hf hg

/-- A Kan fibration which is a weak equivalence is a trivial fibration. -/
lemma rlp_I_of_rlp_J {X Y : SSet.{u}} (p : X ⟶ Y) (hp : J.rlp p)
    (hw : SSetW.IsWeakEquivalence p) : I.rlp p :=
  keyFacts.trivialFibration_of_fibration p hp hw

/-! ### Fibrations over a common base -/

/-- **Base change of a weak equivalence between fibrations over a common base.** -/
theorem fibrations_baseChange_weakEquivalence {U V C C' : SSet.{u}} (u : U ⟶ C) (v : V ⟶ C)
    [Fibration u] [Fibration v] (f : U ⟶ V) (hf : f ≫ v = u) (hw : SSetW.IsWeakEquivalence f)
    (g : C' ⟶ C) :
    SSetW.IsWeakEquivalence (pullback.map u g v g f (𝟙 C') (𝟙 C) (by rw [Category.comp_id, hf])
      (by rw [Category.comp_id, Category.id_comp])) := by
  have hu : J.rlp u := (modelCategoryQuillen.fibration_iff u).1 inferInstance
  have hv : J.rlp v := (modelCategoryQuillen.fibration_iff v).1 inferInstance
  let φ : U ⟶ pullback u v := pullback.lift (𝟙 U) f (by simp [hf])
  let F := (functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).factorizationData φ
  have hπ : J.rlp F.p := F.hp
  let r : F.Z ⟶ U := F.p ≫ pullback.fst u v
  let s : F.Z ⟶ V := F.p ≫ pullback.snd u v
  have hr : J.rlp r := rlp_J_comp hπ (J.rlp.pullback_fst u v hv)
  have hs : J.rlp s := rlp_J_comp hπ (J.rlp.pullback_snd u v hu)
  have hjr : F.i ≫ r = 𝟙 U := by
    simp only [r, ← Category.assoc, F.fac, φ, pullback.lift_fst]
  have hjs : F.i ≫ s = f := by
    simp only [s, ← Category.assoc, F.fac, φ, pullback.lift_snd]
  have hjw : SSetW.IsWeakEquivalence F.i := anodyneExtensions_le_weakEquivalences _ F.hi
  have hrw : SSetW.IsWeakEquivalence r :=
    SSetW.IsWeakEquivalence.of_comp_right hjw (by rw [hjr]; exact SSetW.isWeakEquivalence_id _)
  have hsw : SSetW.IsWeakEquivalence s :=
    SSetW.IsWeakEquivalence.of_comp_right hjw (by rw [hjs]; exact hw)
  have hrs : s ≫ v = r ≫ u := by simp [r, s, pullback.condition]
  let w : F.Z ⟶ C := r ≫ u
  have hR := rlp_I_bcMap r (rlp_I_of_rlp_J r hr hrw) u w rfl g
  have hS := rlp_I_bcMap s (rlp_I_of_rlp_J s hs hsw) v w hrs g
  have hju : F.i ≫ w = u := by simp only [w, ← Category.assoc, hjr, Category.id_comp]
  have e₁ : bcMap F.i w u hju g ≫ bcMap r u w rfl g = 𝟙 _ := by
    rw [bcMap_comp]; apply pullback.hom_ext <;> simp [hjr]
  have e₂ : bcMap F.i w u hju g ≫ bcMap s v w hrs g = bcMap f v u hf g := by
    rw [bcMap_comp]; simp only [hjs]
  have hjg : SSetW.IsWeakEquivalence (bcMap F.i w u hju g) :=
    SSetW.IsWeakEquivalence.of_comp_left (rlp_I_le_weakEquivalences _ hR)
      (by rw [e₁]; exact SSetW.isWeakEquivalence_id _)
  change SSetW.IsWeakEquivalence (bcMap f v u hf g)
  rw [← e₂]
  exact hjg.comp (rlp_I_le_weakEquivalences _ hS)

/-! ### Pullback of an anodyne extension along a Kan fibration -/

section Anodyne

variable {A B Z : SSet.{u}} {i : A ⟶ B}

/-- Two maps into a Kan complex that agree on the source of an anodyne extension are
simplicially homotopic relative to that source. -/
lemma exists_homotopy_rel (hi : anodyneExtensions i) [Mono i] [KanComplex Z] (G₀ G₁ : B ⟶ Z)
    (h : i ≫ G₀ = i ≫ G₁) : ∃ H : B ⊗ Δ[1] ⟶ Z, ι₀ ≫ H = G₀ ∧ ι₁ ≫ H = G₁ ∧
      i ▷ Δ[1] ≫ H = CartesianMonoidalCategory.fst A Δ[1] ≫ i ≫ G₀ := by
  have hU : anodyneExtensions (cylUnion i).ι :=
    anodyneExtensions_unionProd_ι' _ _ (anodyne_range_ι hi)
  have := hasLiftingProperty_terminal (Z := Z) hU
  have sq : CommSq (cylUnionDesc G₀ G₁ h) (cylUnion i).ι (terminal.from Z)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · ext n x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, mem_cylUnion_ι 0 x⟩
    exact this.trans ((cylUnionDesc_app G₀ G₁ h n ⟨_, mem_cylUnion_ι 0 x⟩).trans
      (ite_eq_right (fun h' => (by decide : ¬ ((0 : Fin 2) = 1)) h')))
  · ext n x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, mem_cylUnion_ι 1 x⟩
    exact this.trans ((cylUnionDesc_app G₀ G₁ h n ⟨_, mem_cylUnion_ι 1 x⟩).trans (ite_eq_left rfl))
  · ext n ⟨a, t⟩
    have hmem : ((i.app n a, t) : (B ⊗ Δ[1] : SSet.{u}).obj n) ∈ (cylUnion i).obj n :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨a, rfl⟩)
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, hmem⟩
    have hG : G₁.app n (i.app n a) = G₀.app n (i.app n a) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app h n) a).symm
    change sq.lift.app n (i.app n a, t) = G₀.app n (i.app n a)
    refine this.trans ((cylUnionDesc_app G₀ G₁ h n ⟨_, hmem⟩).trans ?_)
    split_ifs
    · exact hG
    · rfl

/-- Simplices of `Λ[1, 0]` are constant at the vertex `0`. -/
lemma hornOneZero_apply {d : ℕ} (s : (Δ[1] : SSet.{u}) _⦋d⦌) (hs : s ∈ (Λ[1, 0]).obj _)
    (k : Fin (d + 1)) : s k = 0 := by
  obtain ⟨j, hj, hjs⟩ := (mem_horn_iff_notMem_range s 0).1 hs
  have hj1 : j = 1 := by revert hj; fin_cases j <;> simp
  subst hj1
  have : s k ≠ 1 := fun h => hjs ⟨k, h⟩
  omega

lemma eq_ι₀_of_mem_hornOneZero {X : SSet.{u}} {n : SimplexCategoryᵒᵖ} (z : (X ⊗ Δ[1] : SSet.{u}).obj n)
    (hz : z.2 ∈ (Λ[1, 0]).obj n) : z = ι₀.app n z.1 := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨d⟩ := n
  refine Prod.ext rfl (SSet.stdSimplex.ext (n := 1) (d := d) _ _ fun k => ?_)
  rw [hornOneZero_apply z.2 hz k]
  rfl

lemma ι₀_mem_hornOneZero {X : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    (ι₀.app n x).2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨d⟩ := n
  refine (mem_horn_iff_notMem_range _ 0).2 ⟨1, by decide, ?_⟩
  rintro ⟨k, hk⟩
  have : (ι₀.app _ x).2 k = 0 := rfl
  rw [this] at hk
  exact absurd hk (by decide)

/-- **The pullback of an anodyne extension between Kan complexes along a Kan fibration is a weak
equivalence**: the inclusion `j : P ⟶ T` of the restriction `P = X ×_Z T` is a strong deformation
retract up to homotopy, built by lifting a deformation of `Z` onto `X` through `p`. -/
theorem isWeakEquivalence_of_isPullback_anodyne {P T X Z : SSet.{u}} {j : P ⟶ T} {π : P ⟶ X}
    {p : T ⟶ Z} {i : X ⟶ Z} (h : IsPullback j π p i) [Fibration p] (hi : anodyneExtensions i)
    [KanComplex X] [KanComplex Z] : SSetW.IsWeakEquivalence j := by
  have : Mono i := anodyneExtensions_le_monomorphisms _ hi
  obtain ⟨r, hr⟩ := exists_ext hi (𝟙 X)
  obtain ⟨H, h₀, h₁, hrel⟩ := exists_homotopy_rel hi (𝟙 Z) (r ≫ i)
    (by rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])
  let U : (T ⊗ Δ[1]).Subcomplex := (Subcomplex.range j).unionProd Λ[1, 0]
  have hU : anodyneExtensions U.ι := anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι 0)
  have sq : CommSq (U.ι ≫ CartesianMonoidalCategory.fst T Δ[1]) U.ι p (p ▷ Δ[1] ≫ H) := ⟨by
    ext n ⟨⟨t, s⟩, hz⟩
    change p.app n t = H.app n (p.app n t, s)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with hs | ⟨x, rfl⟩
    · have e := eq_ι₀_of_mem_hornOneZero (X := Z) (p.app n t, s) hs
      rw [e]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) (p.app n t)).symm
    · have hw : p.app n (j.app n x) = i.app n (π.app n x) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h.w n) x
      rw [hw]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hrel n)
        ((π.app n x, s) : (X ⊗ Δ[1] : SSet.{u}).obj n)).symm⟩
  have := hU _ (mem_fibrations p)
  let L := sq.lift
  have hL := sq.fac_left
  have hL' : L ≫ p = p ▷ Δ[1] ≫ H := sq.fac_right
  have hL₀ : ι₀ ≫ L = 𝟙 T := by
    ext n t
    have hmem : ι₀.app n t ∈ U.obj n :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (ι₀_mem_hornOneZero t))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hL n) ⟨_, hmem⟩
  have hLj : j ▷ Δ[1] ≫ L = CartesianMonoidalCategory.fst P Δ[1] ≫ j := by
    ext n ⟨x, s⟩
    have hmem : ((j.app n x, s) : (T ⊗ Δ[1] : SSet.{u}).obj n) ∈ U.obj n :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨x, rfl⟩)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hL n) ⟨_, hmem⟩
  have hsq : (ι₁ ≫ L) ≫ p = (p ≫ r) ≫ i := by
    rw [Category.assoc, hL', ← Category.assoc, ι₁_comp, Category.assoc, h₁, Category.assoc]
  let ρ : T ⟶ P := h.lift (ι₁ ≫ L) (p ≫ r) hsq
  have hρj : ρ ≫ j = ι₁ ≫ L := h.lift_fst _ _ _
  have hjρ : j ≫ ρ = 𝟙 P := by
    refine h.hom_ext ?_ ?_
    · rw [Category.assoc, hρj, ← Category.assoc, ← ι₁_comp, Category.assoc, hLj,
        ← Category.assoc]
      simp
    · rw [Category.assoc, h.lift_snd, ← Category.assoc, h.w, Category.assoc, hr]
      simp
  have hom := homotopic_of_homotopy L hL₀ hρj.symm
  unfold SSetW.IsWeakEquivalence
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := (SSet.toTop.map ρ).hom) ?_ ?_
  · rw [← TopCat.hom_comp, ← Functor.map_comp, hjρ, CategoryTheory.Functor.map_id, TopCat.hom_id]
    exact IsWeakHomotopyEquivalence.id
  · rw [← TopCat.hom_comp, ← Functor.map_comp]
    rw [CategoryTheory.Functor.map_id, TopCat.hom_id] at hom
    exact IsWeakHomotopyEquivalence.of_homotopic hom IsWeakHomotopyEquivalence.id

end Anodyne

/-! ### Base change along a Kan fibration of a weak equivalence of Kan complexes -/

/-- **Base change of a weak equivalence between Kan complexes along a Kan fibration**: for
`f : X ⟶ Y` a weak equivalence of Kan complexes and `p : E ⟶ Y` a Kan fibration, the projection
`E ×_Y X ⟶ E` is a weak equivalence. -/
theorem kan_baseChange_weakEquivalence {E X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (p : E ⟶ Y) [Fibration p] (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (pullback.fst p f) := by
  have hp : J.rlp p := (modelCategoryQuillen.fibration_iff p).1 inferInstance
  let F := (functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).factorizationData f
  have hqJ : J.rlp F.p := F.hp
  have : Fibration F.p := (modelCategoryQuillen.fibration_iff _).2 hqJ
  have hiw : SSetW.IsWeakEquivalence F.i := anodyneExtensions_le_weakEquivalences _ F.hi
  have hqw : SSetW.IsWeakEquivalence F.p :=
    SSetW.IsWeakEquivalence.of_comp_right hiw (by rw [F.fac]; exact hf)
  have hqI : I.rlp F.p := rlp_I_of_rlp_J _ hqJ hqw
  have : KanComplex F.Z := isFibrant_of_fibration F.p
  have : Fibration (pullback.snd p F.p) :=
    (modelCategoryQuillen.fibration_iff _).2 (J.rlp.pullback_snd p F.p hp)
  let M : pullback p f ⟶ pullback p F.p :=
    pullback.lift (pullback.fst p f) (pullback.snd p f ≫ F.i)
      (by rw [pullback.condition, Category.assoc, F.fac])
  have hM : IsPullback M (pullback.snd p f) (pullback.snd p F.p) F.i := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p F.p)
    rw [pullback.lift_fst, F.fac]
    exact IsPullback.of_hasPullback p f
  have hMw := isWeakEquivalence_of_isPullback_anodyne hM F.hi
  have e : M ≫ pullback.fst p F.p = pullback.fst p f := pullback.lift_fst _ _ _
  rw [← e]
  exact hMw.comp (rlp_I_le_weakEquivalences _ (I.rlp.pullback_fst p F.p hqI))

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
