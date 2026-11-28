module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineSpace
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.Realization
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Columns
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.CochainToProCohomology
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.Transport
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher-degree étale killing: the predicate and its reductions

The fibre-gluing, contractible-vanishing and coproduct lemmas are stated for a single fixed degree;
`HigherKill` concerns the degrees `q + 2` only.

* `Killable p Z n c`: the class `c ∈ Hⁿ(Sing Z^{an}; 𝔽_p)` dies on some étale surjection `W ⟶ Z`;
* `HigherKill p Z`: every class of degree `q + 2` is killable;
* `killable_of_comp`: killability descends along étale surjections (transitivity);
* `killable_of_cover`: a class whose restrictions to the members of a jointly surjective étale family are
  killable is killable (the coproduct of the killing covers);
* `higherKill_of_vanishing`: `HigherKill p Z` holds when every class of degree `q + 2` vanishes.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Simplicial TopCat Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.EtaleHomotopyType.ConstCoh

/-! ### Fibres over a discrete space (port) -/

section fibres

variable (k : Type) [Field k]
variable {T : TopCat.{0}} {D : Type} [TopologicalSpace D] [DiscreteTopology D] (κ : C(T, D))

/-- The fibre `κ⁻¹{d}`. -/
abbrev fibre (d : D) : TopCat.{0} := TopCat.of (κ ⁻¹' {d})

/-- The inclusion of a fibre. -/
abbrev fibreIncl (d : D) : fibre κ d ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance (n : ℕ) : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected

lemma simplex_const {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) (z : stdSimplex ℝ (Fin (n + 1))) :
    κ (T.toSSetObjEquivSet _ x z) = κ (T.toSSetObjEquivSet _ x (stdSimplex.vertex 0)) :=
  PreconnectedSpace.constant inferInstance (κ.continuous.comp (T.toSSetObjEquivSet _ x).continuous)

/-- The fibre containing a simplex. -/
abbrev dOf {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) : D := κ (T.toSSetObjEquivSet _ x (stdSimplex.vertex 0))

/-- A simplex as a simplex of its fibre. -/
def liftF {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) (d : D) (h : dOf κ x = d) :
    (toSSet.obj (fibre κ d)) _⦋n⦌ :=
  ((fibre κ d).toSSetObjEquivSet _).symm
    ⟨fun z => ⟨T.toSSetObjEquivSet _ x z, (simplex_const κ x z).trans h⟩,
      (T.toSSetObjEquivSet _ x).continuous.subtype_mk _⟩

lemma incl_liftF {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) (d : D) (h : dOf κ x = d) :
    (toSSet.map (fibreIncl κ d)).app _ (liftF κ x d h) = x := by
  apply (T.toSSetObjEquivSet _).injective
  ext z
  rfl

lemma dOf_δ {m : ℕ} (x : (toSSet.obj T) _⦋m + 1⦌) (i : Fin (m + 2)) :
    dOf κ ((toSSet.obj T).δ i x) = dOf κ x := by
  change κ (T.toSSetObjEquivSet _ ((toSSet.obj T).δ i x) (stdSimplex.vertex 0)) = _
  rw [toSSetObjEquivSet_δ_apply]
  exact simplex_const κ x _

lemma liftF_δ {m : ℕ} (x : (toSSet.obj T) _⦋m + 1⦌) (i : Fin (m + 2)) (d : D) (h : dOf κ x = d)
    (h' : dOf κ ((toSSet.obj T).δ i x) = d) :
    liftF κ ((toSSet.obj T).δ i x) d h' = (toSSet.obj (fibre κ d)).δ i (liftF κ x d h) := by
  apply ((fibre κ d).toSSetObjEquivSet _).injective
  refine ContinuousMap.ext fun z => ?_
  rw [toSSetObjEquivSet_δ_apply]
  exact Subtype.ext (toSSetObjEquivSet_δ_apply x i z)

omit [Field k] in
lemma liftF_congr {n : ℕ} (ζ : ∀ d : D, (toSSet.obj (fibre κ d)) _⦋n⦌ → k)
    (x : (toSSet.obj T) _⦋n⦌) (d₁ d₂ : D) (h₁ : dOf κ x = d₁) (h₂ : dOf κ x = d₂) :
    ζ d₁ (liftF κ x d₁ h₁) = ζ d₂ (liftF κ x d₂ h₂) := by
  subst h₁
  subst h₂
  rfl

/-- **A positive-degree singular class vanishing on every fibre of a map to a discrete space
vanishes.** -/
theorem eq_zero_of_fibres {m : ℕ} (c : H k (toSSet.obj T) (m + 1))
    (h : ∀ d : D, Hmap k (toSSet.map (fibreIncl κ d)) (m + 1) c = 0) : c = 0 := by
  obtain ⟨φ, rfl⟩ := cls_surj c
  have hz : ∀ d : D, ∃ ζ : (toSSet.obj (fibre κ d)) _⦋m⦌ → k,
      precompK k ((toSSet.map (fibreIncl κ d)).app _) φ.1 = simpD k _ m ζ := fun d => by
    have := h d
    rw [Hmap_cls, cls_eq_zero_iff] at this
    exact this
  choose ζ hζ using hz
  rw [cls_eq_zero_iff]
  refine ⟨fun τ => ζ (dOf κ τ) (liftF κ τ _ rfl), funext fun σ => ?_⟩
  have e := congrFun (hζ (dOf κ σ)) (liftF κ σ _ rfl)
  change φ.1 ((toSSet.map (fibreIncl κ _)).app _ (liftF κ σ _ rfl)) = _ at e
  rw [incl_liftF] at e
  rw [e, Diag.simpD_apply', Diag.simpD_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [liftF_congr k κ ζ ((toSSet.obj T).δ i σ) _ (dOf κ σ) rfl (dOf_δ κ σ i)]
  rw [liftF_δ κ σ i (dOf κ σ) rfl]

end fibres

/-! ### Contractible spaces (port) -/

section contractible

variable (k : Type) [Field k]

/-- `Sing` of a point is the constant simplicial set on a point. -/
def singPointIso : (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{1} ≅ toSSet.obj (TopCat.of PUnit) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun _ => ((TopCat.of PUnit).toSSetObjEquiv n).symm (ContinuousMap.const _ PUnit.unit)
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun x => by
        apply ((TopCat.of PUnit).toSSetObjEquiv n).injective
        ext z })
    (fun {n n'} θ => by
      ext x
      apply ((TopCat.of PUnit).toSSetObjEquiv n').injective
      ext z)

lemma H_succ_point_eq_zero {m : ℕ} (c : H k (toSSet.obj (TopCat.of PUnit)) (m + 1)) : c = 0 := by
  have h0 : Hmap k singPointIso.hom (m + 1) c = 0 := Artin.constH_succ_eq_zero k _ m _
  have := Hmap_hom_inv_apply (k := k) singPointIso.symm (m + 1) c
  rw [Iso.symm_hom, Iso.symm_inv, h0, map_zero] at this
  exact this.symm

/-- **Positive-degree singular cohomology of a contractible space vanishes.** -/
theorem H_succ_eq_zero_of_contractible (T : TopCat.{0}) [ContractibleSpace T] {m : ℕ}
    (c : H k (toSSet.obj T) (m + 1)) : c = 0 := by
  let e : ContinuousMap.HomotopyEquiv T Unit := (ContractibleSpace.hequiv_unit T).some
  let f : T ⟶ TopCat.of PUnit := TopCat.ofHom e.toFun
  have hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f.hom :=
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv e
  obtain ⟨c₀, rfl⟩ := (Hmap_bijective_of_isWeakEquivalence k _
    (AnalyticMiddle.sing_weq f hf) (m + 1)).2 c
  rw [H_succ_point_eq_zero k c₀, map_zero]

end contractible

/-! ### Coproducts of complex schemes (port) -/

section sigma

variable {ι : Type} [TopologicalSpace ι] (X : ι → Scheme.{0}) (s : ∀ i, X i ⟶ SpecC)

/-- The summand index of a point of the coproduct. -/
def sigmaIdx : C(Pt (Sigma.desc s), ι) :=
  ⟨fun x => ((sigmaPtHomeomorph X s).symm x).1,
    (continuous_sigma fun _ => continuous_const).comp (sigmaPtHomeomorph X s).symm.continuous⟩

/-- The inclusion of a summand. -/
abbrev sigmaIncl (i : ι) : Pt (s i) → Pt (Sigma.desc s) :=
  Pt.map (s i) (Sigma.ι X i) (Sigma.ι_desc _ _)

omit [TopologicalSpace ι] in
lemma sigmaIncl_eq (i : ι) (y : Pt (s i)) : sigmaIncl X s i y = sigmaPtHomeomorph X s ⟨i, y⟩ := rfl

lemma sigmaIdx_incl (i : ι) (y : Pt (s i)) : sigmaIdx X s (sigmaIncl X s i y) = i := by
  change ((sigmaPtHomeomorph X s).symm (sigmaPtHomeomorph X s ⟨i, y⟩)).1 = i
  rw [Homeomorph.symm_apply_apply]

omit [TopologicalSpace ι] in
lemma isEmbedding_sigmaIncl (i : ι) : IsEmbedding (sigmaIncl X s i) :=
  (isOpenEmbedding_Pt_map_of_isOpenImmersion (Sigma.desc s) (s i) (Sigma.ι X i)
    (Sigma.ι_desc _ _)).1.isEmbedding

lemma range_sigmaIncl (i : ι) :
    Set.range (sigmaIncl X s i) = sigmaIdx X s ⁻¹' {i} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact sigmaIdx_incl X s i y
  · intro hx
    obtain ⟨⟨j, y⟩, hy⟩ := (sigmaPtHomeomorph X s).surjective x
    have hj : j = i := by
      have := hx
      change ((sigmaPtHomeomorph X s).symm x).1 = i at this
      rw [← hy, Homeomorph.symm_apply_apply] at this
      exact this
    subst hj
    exact ⟨y, (sigmaIncl_eq X s j y).trans hy⟩

/-- The summand `P(X_i)` as the fibre of `sigmaIdx` over `i`. -/
def fibreHomeo (i : ι) : Pt (s i) ≃ₜ sigmaIdx X s ⁻¹' {i} :=
  (isEmbedding_sigmaIncl X s i).toHomeomorph.trans (Homeomorph.setCongr (range_sigmaIncl X s i))

end sigma

/-! ### Killable classes -/

variable (p : ℕ) [Fact p.Prime]

/-- A class of `Hⁿ(Sing Z^{an}; 𝔽_p)` is **killable** if it dies on some étale surjection. -/
def Killable (Z : Over SpecC) (n : ℕ) (c : H (ZMod p) (toSSet.obj (ptFunctor.obj Z)) n) : Prop :=
  ∃ (W : Over SpecC) (g : W ⟶ Z), Etale g.left ∧ Surjective g.left ∧
    Hmap (ZMod p) (toSSet.map (ptFunctor.map g)) n c = 0

/-- **Higher killing on `Z`**: every class of degree `q + 2` is killable. -/
def HigherKill (Z : Over SpecC) : Prop :=
  ∀ (q : ℕ) (c : H (ZMod p) (toSSet.obj (ptFunctor.obj Z)) (q + 2)), Killable p Z (q + 2) c

variable {p}

lemma killable_zero (Z : Over SpecC) (n : ℕ) : Killable p Z n 0 :=
  ⟨Z, 𝟙 Z, by rw [Over.id_left]; infer_instance, by rw [Over.id_left]; infer_instance, map_zero _⟩

/-- **Transitivity**: if the pullback of `c` along an étale surjection is killable, so is `c`. -/
theorem killable_of_comp {Z Y : Over SpecC} (g : Y ⟶ Z) (hge : Etale g.left) (hgs : Surjective g.left)
    {n : ℕ} (c : H (ZMod p) (toSSet.obj (ptFunctor.obj Z)) n)
    (h : Killable p Y n (Hmap (ZMod p) (toSSet.map (ptFunctor.map g)) n c)) : Killable p Z n c := by
  obtain ⟨W, f, hfe, hfs, hf⟩ := h
  refine ⟨W, f ≫ g, ?_, ?_, ?_⟩
  · rw [Over.comp_left]; haveI := hfe; haveI := hge; infer_instance
  · rw [Over.comp_left]; haveI := hfs; haveI := hgs; infer_instance
  · rw [Functor.map_comp, Functor.map_comp, Hmap_comp_apply, hf]

/-- **Killability is local for jointly surjective étale families.** -/
theorem killable_of_cover (Z : Over SpecC) {ι : Type} (U : ι → Over SpecC)
    (u : ∀ i, U i ⟶ Z) (he : ∀ i, Etale (u i).left)
    (hs : ⋃ i, Set.range (u i).left = Set.univ) {m : ℕ}
    (c : H (ZMod p) (toSSet.obj (ptFunctor.obj Z)) (m + 1))
    (hK : ∀ i, Killable p (U i) (m + 1) (Hmap (ZMod p) (toSSet.map (ptFunctor.map (u i))) (m + 1) c)) :
    Killable p Z (m + 1) c := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  choose W g hge hgs hc using hK
  let Wl : ι → Scheme.{0} := fun i => (W i).left
  let s : ∀ i, Wl i ⟶ SpecC := fun i => (W i).hom
  let WW : Over SpecC := Over.mk (Sigma.desc s)
  let G : WW ⟶ Z := Over.homMk (Sigma.desc fun i => (g i ≫ u i).left) (by
    change Sigma.desc (fun i => (g i ≫ u i).left) ≫ Z.hom = Sigma.desc s
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
    exact Over.w (g i ≫ u i))
  refine ⟨WW, G, ?_, ?_, ?_⟩
  · change Etale (Sigma.desc fun i => (g i ≫ u i).left)
    have : IsZariskiLocalAtSource @Etale :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    refine IsZariskiLocalAtSource.sigmaDesc fun i => ?_
    have := hge i
    have := he i
    change Etale ((g i).left ≫ (u i).left)
    infer_instance
  · change Surjective (Sigma.desc fun i => (g i ≫ u i).left)
    refine Surjective.sigmaDesc_of_union_range_eq_univ ?_
    refine Set.eq_univ_of_forall fun z => ?_
    have hz : z ∈ ⋃ i, Set.range (u i).left := hs ▸ Set.mem_univ z
    obtain ⟨i, ⟨y, rfl⟩⟩ := Set.mem_iUnion.1 hz
    obtain ⟨w, rfl⟩ := (hgs i).surj y
    refine Set.mem_iUnion.2 ⟨i, w, ?_⟩
    rw [Over.comp_left, Scheme.Hom.comp_apply]
  · let κ : C(ptFunctor.obj WW, ι) := sigmaIdx Wl s
    refine eq_zero_of_fibres (ZMod p) κ _ fun i => ?_
    let hi : fibre κ i ⟶ ptFunctor.obj (W i) := TopCat.ofHom
      ⟨(fibreHomeo Wl s i).symm, (fibreHomeo Wl s i).symm.continuous⟩
    have hfac : fibreIncl κ i ≫ ptFunctor.map G = hi ≫ ptFunctor.map (g i) ≫ ptFunctor.map (u i) := by
      ext x
      obtain ⟨y, rfl⟩ := (fibreHomeo Wl s i).surjective x
      apply Subtype.ext
      change (y.1 ≫ Sigma.ι Wl i) ≫ Sigma.desc (fun i => (g i ≫ u i).left) =
        (((fibreHomeo Wl s i).symm (fibreHomeo Wl s i y)).1 ≫ (g i).left) ≫ (u i).left
      rw [Homeomorph.symm_apply_apply, Category.assoc, Sigma.ι_desc, Over.comp_left, Category.assoc]
    rw [← Hmap_comp_apply, ← Functor.map_comp, hfac, Functor.map_comp, Functor.map_comp,
      Hmap_comp_apply, Hmap_comp_apply, hc i, map_zero]

/-- `HigherKill` when the cohomology in degrees `≥ 2` vanishes. -/
theorem higherKill_of_vanishing (Z : Over SpecC)
    (h : ∀ (q : ℕ) (c : H (ZMod p) (toSSet.obj (ptFunctor.obj Z)) (q + 2)), c = 0) :
    HigherKill p Z := fun q c => h q c ▸ killable_zero Z (q + 2)

instance (n : ℕ) : ContractibleSpace (ptFunctor.obj (Over.mk (affStr n))) := by
  have : ContractibleSpace (Set.univ : Set (Fin n → ℂ)) :=
    (convex_univ : Convex ℝ (Set.univ : Set (Fin n → ℂ))).contractibleSpace Set.univ_nonempty
  have : ContractibleSpace (Fin n → ℂ) := (Homeomorph.Set.univ (Fin n → ℂ)).symm.contractibleSpace
  exact (affPtCoordHomeomorph n).contractibleSpace

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
