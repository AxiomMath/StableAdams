module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMapNaturality
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.SourceTriangle
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The source map `ℓ_A : N A ⟶ L(A, W)` is a monomorphism

Record `canonical-hammock-localization-source-monomorphism`.

* `toH0_map_injective`: `toH0` is faithful: distinct arrows have distinct normal forms of their
  single forward columns (an identity normalizes to the empty word, a non-identity single forward
  column is already reduced);
* `unit_vertex_injective`: the unit `K ⟶ Sing |K|` of the retained realization–singular adjunction is
  injective on vertices — tested against the indiscrete two-point space: the actual map
  `K ⟶ Sing(Bool_ind)`, `σ ↦ (t ↦ [∑_{k : σ_k = v} t_k = 1])`, separates `v` from every other
  vertex, and factors through the unit by the triangle identity;
* `ell_injective`: `ℓ_A` is injective on simplices;
* **`ell_mono`**: `ℓ_A = N(toH0) ≫ (N ⟶ N_hc) ≫ N_hc(η)` is a monomorphism.
-/

open CategoryTheory Limits Simplicial Opposite

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

section Faithful

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

lemma isId_fwd_aux {q : ℕ} {F G : VChain W q} (e : Column F G) (he : Column.IsId e) :
    ∀ α : F.F ⟶ G.F, e = Column.fwd α → F = G ∧ HEq α (𝟙 F.F) := by
  cases he with
  | fwd => intro α h; exact ⟨rfl, heq_of_eq (Column.fwd.inj h).symm⟩
  | bwd h => intro α h'; cases h'

variable [W.IsMultiplicative]

/-- The single forward column of `f`. -/
abbrev fwdCol {X Y : C} (f : X ⟶ Y) : Column (VChain.const (W := W) 0 X) (VChain.const 0 Y) :=
  Column.fwd ((Functor.const _).map f)

lemma singleFwd_eq {X Y : C} (f : X ⟶ Y) : singleFwd (W := W) f = Quiver.Path.nil.cons (fwdCol f) :=
  rfl

/-- An identity column `fwd (const f)` forces `X = Y` and `f = 𝟙`. -/
lemma eq_id_of_isId {X Y : C} (f : X ⟶ Y) (h : Column.IsId (fwdCol (W := W) f)) :
    ∃ _ : X = Y, HEq f (𝟙 X) := by
  obtain ⟨h1, h2⟩ := isId_fwd_aux _ h _ rfl
  have e := VChain.const_injective 0 h1
  subst e
  refine ⟨rfl, heq_of_eq ?_⟩
  have h3 := congrArg (fun α : (VChain.const (W := W) 0 X).F ⟶ (VChain.const 0 X).F => α.app 0)
    (eq_of_heq h2)
  exact h3

lemma norm_singleFwd_of_not {X Y : C} (f : X ⟶ Y) (h : ¬ Column.IsId (fwdCol (W := W) f)) :
    norm (singleFwd (W := W) f) = Quiver.Path.nil.cons (fwdCol f) := by
  rw [singleFwd_eq, norm_cons, norm_nil, push_of_lastNotSame Quiver.Path.nil _ h trivial]

/-- **`toH0` is faithful.** -/
theorem toH0_map_injective {X Y : C} (f g : X ⟶ Y) (h : (toH0 W).map f = (toH0 W).map g) : f = g := by
  have h' : norm (singleFwd (W := W) f) = norm (singleFwd (W := W) g) := congrArg Subtype.val h
  by_cases hf : Column.IsId (fwdCol (W := W) f) <;> by_cases hg : Column.IsId (fwdCol (W := W) g)
  · obtain ⟨-, hf'⟩ := eq_id_of_isId f hf
    obtain ⟨-, hg'⟩ := eq_id_of_isId g hg
    exact eq_of_heq (hf'.trans hg'.symm)
  · obtain ⟨e, -⟩ := eq_id_of_isId f hf
    subst e
    rw [norm_singleFwd_of_not g hg, singleFwd_eq, norm_cons, norm_nil, push_id _ hf] at h'
    cases h'
  · obtain ⟨e, -⟩ := eq_id_of_isId g hg
    subst e
    rw [norm_singleFwd_of_not f hf, singleFwd_eq, norm_cons, norm_nil, push_id _ hg] at h'
    cases h'
  · rw [norm_singleFwd_of_not f hf, norm_singleFwd_of_not g hg] at h'
    have h2 := (Quiver.Path.cons.inj h').2.2
    have h3 := Column.fwd.inj (eq_of_heq h2)
    exact congrArg (fun α : (VChain.const (W := W) 0 X).F ⟶ (VChain.const 0 Y).F => α.app 0) h3

end Faithful

/-! ### The unit `K ⟶ Sing |K|` is injective on vertices -/

section Unit

/-- The indiscrete two-point space. -/
def IndB : Type u := ULift.{u} Bool

instance : TopologicalSpace IndB.{u} := ⊤

/-- The indiscrete two-point space as an object of `TopCat`. -/
abbrev indB : TopCat.{u} := TopCat.of IndB.{u}

variable {K : SSet.{u}} (v : K _⦋0⦌)

/-- The `k`-th vertex of a simplex. -/
abbrev vtx {U : SimplexCategoryᵒᵖ} (σ : K.obj U) (k : Fin (U.unop.len + 1)) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ U.unop k).op σ

open Classical in
/-- The barycentric weight of the vertex `v` in a simplex `σ`, tested for being `1`. -/
def wt {U : SimplexCategoryᵒᵖ} (σ : K.obj U) (t : stdSimplex ℝ (Fin (U.unop.len + 1))) : IndB.{u} :=
  ULift.up (decide (∑ k with vtx σ k = v, (t : Fin _ → ℝ) k = 1))

lemma vtx_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (σ : K.obj U) (k : Fin (V.unop.len + 1)) :
    vtx (K.map θ σ) k = vtx σ (θ.unop.toOrderHom k) := by
  simp only [vtx, ← Functor.map_comp_apply]
  congr 2

open Classical in
lemma wt_sum {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (σ : K.obj U)
    (t : stdSimplex ℝ (Fin (V.unop.len + 1))) :
    ∑ k with vtx (K.map θ σ) k = v, (t : Fin _ → ℝ) k =
      ∑ j with vtx σ j = v, (stdSimplex.map θ.unop t : Fin _ → ℝ) j := by
  simp only [Models.coord_formula, vtx_map]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun k => vtx σ (θ.unop.toOrderHom k) = v)
    (t := Finset.univ.filter fun j => vtx σ j = v) (g := fun k => θ.unop.toOrderHom k)
    (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨by rw [show θ.unop.toOrderHom k = j from h]; exact hj, h⟩

/-- **The separating map** `K ⟶ Sing(Bool_ind)`. -/
def sepMap : K ⟶ TopCat.toSSet.obj indB.{u} where
  app U := TypeCat.ofHom fun σ => (indB.toSSetObjEquivSet U).symm ⟨wt v σ, continuous_top⟩
  naturality U V θ := by
    ext σ
    change (indB.toSSetObjEquivSet V).symm ⟨wt v (K.map θ σ), continuous_top⟩ =
      (TopCat.toSSet.obj indB).map θ.unop.op
        ((indB.toSSetObjEquivSet U).symm ⟨wt v σ, continuous_top⟩)
    rw [TopCat.toSSetObjEquivSet_symm_naturality]
    symm
    congr 1
    ext t
    change wt v σ (stdSimplex.map θ.unop t) = wt v (K.map θ σ) t
    unfold wt
    rw [wt_sum]

lemma vtx_zero (w : K _⦋0⦌) (k : Fin 1) : vtx w k = w := by
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ k = 𝟙 _ := by ext i : 3; fin_cases i; fin_cases k; rfl
  simp only [vtx, unop_op]
  rw [this, op_id, Functor.map_id_apply]

/-- The unique point of the topological `0`-simplex. -/
def pt0 : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

open Classical in
lemma sepMap_vertex (w : K _⦋0⦌) :
    indB.toSSetObjEquivSet _ ((sepMap v).app _ w) pt0 = ULift.up (decide (w = v)) := by
  change wt v w pt0 = _
  unfold wt
  congr 1
  by_cases h : w = v
  · subst h
    simp [vtx_zero, pt0]
  · simp [vtx_zero, h, pt0]

open Classical in
/-- **The unit `K ⟶ Sing |K|` of the retained adjunction is injective on vertices.** -/
theorem unit_vertex_injective (K : SSet.{u}) :
    Function.Injective ((Models.CoordinateSimplex.sSetTopAdj.unit.app K).app (op ⦋0⦌)) := by
  intro v w h
  let adj := Models.CoordinateSimplex.sSetTopAdj.{u}
  let ι := Models.CoordinateSimplex.toSSetIsoBaseline.{u}.app indB
  let ψ := (adj.homEquiv K indB).symm (sepMap v ≫ ι.inv)
  have hψ : (adj.unit.app K ≫ Models.CoordinateSimplex.toSSet.map ψ) ≫ ι.hom = sepMap v := by
    rw [(adj.homEquiv_unit _ _ ψ).symm.trans (Equiv.apply_symm_apply _ _), Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have e : (sepMap v).app _ v = (sepMap v).app _ w := by
    rw [← hψ]
    change (Models.CoordinateSimplex.toSSet.map ψ ≫ ι.hom).app _ ((adj.unit.app K).app _ v) =
      (Models.CoordinateSimplex.toSSet.map ψ ≫ ι.hom).app _ ((adj.unit.app K).app _ w)
    rw [h]
  have e2 : (ULift.up (decide (v = v)) : IndB.{u}) = ULift.up (decide (w = v)) := by
    rw [← sepMap_vertex v v, ← sepMap_vertex v w, e]
  have h3 : decide (v = v) = decide (w = v) := congrArg ULift.down e2
  by_contra hne
  have h4 : decide (w = v) = false := decide_eq_false (Ne.symm hne)
  have h5 : decide (v = v) = true := decide_eq_true rfl
  rw [h4, h5] at h3
  exact Bool.noConfusion h3

end Unit

/-! ### `ℓ_A` is a monomorphism -/

section Ell

open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy SimplicialCategory CartesianMonoidalCategory
  MonoidalCategory

variable {C : Type (max u v)} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

lemma eHomEquiv_eta_heq {a a' b b' : HCat W} (ha : a = a') (hb : b = b') (f : a ⟶ b) (g : a' ⟶ b')
    {K : SSet.{max u v}} (s : K _⦋0⦌)
    (h : HEq ((toUnit K ≫ eHomEquiv SSet.{max u v} f) ≫ η.app (sHom a b))
      ((toUnit K ≫ eHomEquiv SSet.{max u v} g) ≫ η.app (sHom a' b'))) :
    HEq f g := by
  subst ha hb
  have e := congrArg (fun φ => φ.app (op ⦋0⦌) s) (eq_of_heq h)
  have e' := unit_vertex_injective _ e
  exact heq_of_eq ((eHomEquiv SSet.{max u v}).injective (BifibrantComparisonSourceTriangle.unit_hom_ext _ _ e'))

lemma toH0_heq_injective {X Y X' Y' : C} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : HEq ((toH0 W).map f) ((toH0 W).map g)) : HEq f g := by
  subst hX hY
  exact heq_of_eq (toH0_map_injective f g (eq_of_heq h))

variable (W) in
/-- **`ℓ_A` is injective on simplices.** -/
theorem ell_injective (n : ℕ) : Function.Injective ((ell W).app (op ⦋n⦌)) := by
  intro x y h
  have hobj : ∀ i, x.obj i = y.obj i := fun i =>
    congrArg (fun F => ofQ (EnrichedFunctor.obj F (SimplicialThickening.mk (ULift.up i)))) h
  refine Functor.hext hobj fun i j f => ?_
  have hle : (ULift.up i : ULift.{max u v} (Fin (n + 1))) ≤ ULift.up j := show i ≤ j from leOfHom f
  have hm := congr_arg_heq (fun F => EnrichedFunctor.map F (SimplicialThickening.mk (ULift.up i))
    (SimplicialThickening.mk (ULift.up j))) h
  simp only at hm
  change HEq (EnrichedFunctor.map ((MappingComplexComponents.nerveToCoherent (HCat W)).app (op ⦋n⦌) (x ⋙ toH0 W))
      (SimplicialThickening.mk (ULift.up i)) (SimplicialThickening.mk (ULift.up j)) ≫ η.app _)
    (EnrichedFunctor.map ((MappingComplexComponents.nerveToCoherent (HCat W)).app (op ⦋n⦌) (y ⋙ toH0 W))
      (SimplicialThickening.mk (ULift.up i)) (SimplicialThickening.mk (ULift.up j)) ≫ η.app _) at hm
  rw [MappingComplexComponents.nerveToCoherent_map _ hle, MappingComplexComponents.nerveToCoherent_map _ hle] at hm
  have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  rw [hf]
  have h2 := eHomEquiv_eta_heq (hobj i) (hobj j) _ _ (BifibrantComparisonSourceTriangle.ivl _ _ hle) hm
  exact toH0_heq_injective (hobj i) (hobj j) _ _ h2

/-- **`canonical-hammock-localization-source-monomorphism`**: `ℓ_A : N A ⟶ L(A, W)` is a
monomorphism. -/
instance ell_mono : Mono (ell W) := by
  have : ∀ n, Mono ((ell W).app n) := fun n => (mono_iff_injective _).2 (by
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with
    | _ n => exact ell_injective W n)
  exact NatTrans.mono_of_mono_app _

end Ell

end StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty
