module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.ConeCollapse
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.ProductHornExtension
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorization

@[expose] public section

/-!
# Powers of quasicategories and the evaluations of `EqArr`

For a quasicategory `Y`: `Y^K` is a quasicategory, `EqArr(Y)` is a quasicategory, the endpoint map
`(e₀, e₁) : EqArr(Y) → Y × Y` is an inner fibration, and each `eᵢ : EqArr(Y) → Y` has the right
lifting property against every boundary inclusion, hence against every monomorphism.

`(e₀, e₁)` on `Y^I` is a retract of the restriction `Y^I → Y^{∂I}` (an inner fibration); a horn in
`EqArr(Y)` of dimension `≥ 2` contains every vertex, so its fillers in `Y^I` stay in the full
subcomplex. For `e₀` the boundary problem is adjoint to the extension along
`(Λ^0[1] × Δ[n]) ∪ (Δ[1] × ∂Δ[n])`, solved by the prism pairing with the vertical equivalence at
vertex `0` (`ExtremeEdge.lift_zero`); `e₁` follows by the opposite adapter.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace EqArrPow

universe u

open SSet FunComplex QCat ProductCone ConeCollapse

/-! ### `∂Δ[1]` and `Y^{∂I} ≅ Y × Y` (as a retraction) -/

/-- The boundary `∂Δ[1]`. -/
abbrev Bd : SSet.{u} := ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})

/-- The (constant) value of a simplex of `∂Δ[1]`. -/
noncomputable def bval {W : SimplexCategoryᵒᵖ} (s : Bd.{u}.obj W) : Fin 2 :=
  (stdSimplex.objEquiv s.1).toOrderHom 0

lemma bd_const {W : SimplexCategoryᵒᵖ} (s : Bd.{u}.obj W) (k : Fin (W.unop.len + 1)) :
    (stdSimplex.objEquiv s.1).toOrderHom k = bval s := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range (d := W.unop.len) s.1).1 s.2
  have h1 : (stdSimplex.objEquiv s.1).toOrderHom k ≠ j := fun e => hj ⟨k, e⟩
  have h2 : (stdSimplex.objEquiv s.1).toOrderHom 0 ≠ j := fun e => hj ⟨0, e⟩
  unfold bval
  apply Fin.ext
  have := Fin.val_ne_of_ne h1
  have := Fin.val_ne_of_ne h2
  have : ((stdSimplex.objEquiv s.1).toOrderHom k).val < 2 := ((stdSimplex.objEquiv s.1).toOrderHom k).isLt
  have : ((stdSimplex.objEquiv s.1).toOrderHom 0).val < 2 := ((stdSimplex.objEquiv s.1).toOrderHom 0).isLt
  have : j.val < 2 := j.isLt
  omega

lemma bval_map {W V : SimplexCategoryᵒᵖ} (θ : W ⟶ V) (s : Bd.{u}.obj W) : bval (Bd.map θ s) = bval s :=
  bd_const s _

/-- The vertex `i` of `∂Δ[1]` in degree `U`. -/
def bpt (i : Fin 2) (U : SimplexCategoryᵒᵖ) : Bd.{u}.obj U :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ i), by
    rw [mem_boundary_iff_notMem_range (d := U.unop.len)]
    refine ⟨i.rev, fun ⟨k, hk⟩ => ?_⟩
    have : i = i.rev := hk
    have := congrArg Fin.val this
    simp only [Fin.val_rev] at this
    omega⟩

lemma bval_bpt (i : Fin 2) (U : SimplexCategoryᵒᵖ) : bval (bpt.{u} i U) = i := rfl

lemma bpt_map (i : Fin 2) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) : Bd.{u}.map θ (bpt i U) = bpt i V := rfl

variable (Y : SSet.{u})

/-- The map `∂Δ[1] × Δ[U] → Y` given by `(y₀, y₁)`. -/
noncomputable def ψApp {U : SimplexCategoryᵒᵖ} (y : (Y ⊗ Y : SSet.{u}).obj U) :
    Bd.{u} ⊗ stdSimplex.obj U.unop ⟶ Y where
  app W := ↾fun z => (SSet.yonedaEquiv.symm (if bval z.1 = 0 then y.1 else y.2)).app W z.2
  naturality W V θ := ConcreteCategory.hom_ext _ _ fun z => by
    change (SSet.yonedaEquiv.symm (if bval (Bd.map θ z.1) = 0 then y.1 else y.2)).app V
      ((stdSimplex.obj U.unop).map θ z.2) = Y.map θ _
    rw [bval_map]
    exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm (if bval z.1 = 0 then y.1 else y.2)) θ z.2

/-- **`ψ : Y × Y → Y^{∂I}`.** -/
noncomputable def ψ : Y ⊗ Y ⟶ mapObj Bd.{u} Y where
  app U := ↾fun y => ψApp Y y
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun y => by
    refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun z => ?_)
    change (SSet.yonedaEquiv.symm (if bval z.1 = 0 then Y.map θ y.1 else Y.map θ y.2)).app W z.2 =
      (SSet.yonedaEquiv.symm (if bval z.1 = 0 then y.1 else y.2)).app W ((stdSimplex.map θ.unop).app W z.2)
    have e : (if bval z.1 = 0 then Y.map θ y.1 else Y.map θ y.2) = Y.map θ.unop.op (if bval z.1 = 0 then y.1 else y.2) := by
      split_ifs <;> rfl
    rw [e, ← yonedaEquiv_symm_naturality_left]
    rfl

/-- Evaluation `Y^{∂I} → Y` at the vertex `i`. -/
noncomputable def evB (i : Fin 2) : mapObj Bd.{u} Y ⟶ Y where
  app U := ↾fun f => ev f (bpt i U)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => by
    change ev ((mapObj Bd.{u} Y).map θ f) (bpt i V) = Y.map θ (ev f (bpt i U))
    rw [← ev_map]
    rfl

/-- **`χ : Y^{∂I} → Y × Y`.** -/
noncomputable def χ : mapObj Bd.{u} Y ⟶ Y ⊗ Y := lift (evB Y 0) (evB Y 1)

/-- The endpoint map `(e₀, e₁) : Y^I → Y × Y`. -/
noncomputable def ends : pathObj Y ⟶ Y ⊗ Y := lift (eval Y 0) (eval Y 1)

lemma ψ_χ : ψ Y ≫ χ Y = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
    change (SSet.yonedaEquiv.symm (if bval (bpt.{u} 0 U) = 0 then y.1 else y.2)).app U (idS U) = y.1
    rw [bval_bpt, ite_eq_left_iff.2 (fun h => absurd rfl h), yonedaEquiv_symm_app]
    change Y.map (𝟙 _) y.1 = y.1
    rw [Functor.map_id_apply]
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
    change (SSet.yonedaEquiv.symm (if bval (bpt.{u} 1 U) = 0 then y.1 else y.2)).app U (idS U) = y.2
    rw [bval_bpt, ite_eq_right_iff.2 (fun h => absurd h (by decide)), yonedaEquiv_symm_app]
    change Y.map (𝟙 _) y.2 = y.2
    rw [Functor.map_id_apply]

lemma restr_χ : restr (X := Y) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ χ Y = ends Y := by
  apply CartesianMonoidalCategory.hom_ext
  all_goals refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
  all_goals rfl

lemma ends_ψ : ends Y ≫ ψ Y = restr (X := Y) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun z => ?_)
  change (SSet.yonedaEquiv.symm (if bval z.1 = 0 then (eval Y 0).app U f else (eval Y 1).app U f)).app W z.2 =
    f.app W (z.1.1, z.2)
  have e : (if bval z.1 = 0 then (eval Y 0).app U f else (eval Y 1).app U f) = (eval Y (bval z.1)).app U f := by
    split_ifs with h
    · rw [h]
    · rw [show bval z.1 = 1 from by
        have := (bval z.1).isLt; apply Fin.ext; have := Fin.val_ne_of_ne h; simp at this ⊢; omega]
  rw [e, eval_app, Equiv.symm_apply_apply]
  change f.app W ((stdSimplex.map (SimplexCategory.const U.unop ⦋1⦌ (bval z.1))).app W z.2, z.2) = _
  congr 2
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact (bd_const z.1 k).symm

/-- **The endpoint map `Y^I → Y × Y` is an inner fibration**, a retract of `Y^I → Y^{∂I}`. -/
theorem ends_innerFibration [Y.Quasicategory] : InnerFibration (ends Y) := by
  have hr := restr_innerFibration (X := Y) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  constructor
  intro A B j hj
  have := hr.mem j hj
  constructor
  intro a b sq
  have sq' : CommSq a j (restr (X := Y) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) (b ≫ ψ Y) :=
    ⟨by rw [← ends_ψ, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨{ l := sq'.lift, fac_left := sq'.fac_left, fac_right := ?_ }⟩⟩
  rw [← restr_χ, ← Category.assoc, sq'.fac_right, Category.assoc, ψ_χ, Category.comp_id]


/-! ### The full subcomplex `EqArr(Y)` -/

section EqArr

variable [Y.Quasicategory]

/-- The vertex `k` of `Δ[n]`. -/
abbrev vx {n : ℕ} (k : Fin (n + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)

lemma vertexOf_yonedaEquiv {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ pathObj Y) (k : Fin (n + 1)) :
    vertexOf (SSet.yonedaEquiv σ) k = SSet.yonedaEquiv (vx k ≫ σ) :=
  SSet.yonedaEquiv_naturality _ _

lemma vertexOf_zero (x : (pathObj Y) _⦋0⦌) : vertexOf x 0 = x := by
  unfold vertexOf
  rw [show SimplexCategory.const ⦋0⦌ (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop 0 = 𝟙 _ from by
    ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]

/-- A vertex of `EqArr(Y)` is an equivalence edge. -/
lemma isEquivEdge_of_vertex (x : (EqArr (X := Y) : SSet.{u}) _⦋0⦌) :
    IsEquivEdge (SSet.Edge.mk' (vertexEdgeSimplex x.1)) := by
  have := x.2 0
  rw [vertexOf_zero] at this
  exact this

/-- **A simplex of `Y^I` all of whose vertices factor through `EqArr(Y)` is in `EqArr(Y)`.** -/
lemma mem_eqArr {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ pathObj Y)
    (h : ∀ k : Fin (n + 1), ∃ x : (EqArr (X := Y) : SSet.{u}) _⦋0⦌, x.1 = SSet.yonedaEquiv (vx k ≫ σ)) :
    SSet.yonedaEquiv σ ∈ (EqArr (X := Y)).obj _ := fun k => by
  obtain ⟨x, hx⟩ := h k
  rw [vertexOf_yonedaEquiv, ← hx]
  exact isEquivEdge_of_vertex Y x

/-- The factorization through `EqArr(Y)`. -/
noncomputable def toEqArr {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ pathObj Y) (h : SSet.yonedaEquiv σ ∈ (EqArr (X := Y)).obj _) :
    (Δ[n] : SSet.{u}) ⟶ (EqArr (X := Y) : SSet.{u}) :=
  Subcomplex.lift σ (by rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]; exact h)

lemma toEqArr_ι {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ pathObj Y) (h) : toEqArr Y σ h ≫ (EqArr (X := Y)).ι = σ := rfl

/-- Every vertex of `Δ[n]`, `n ≥ 2`, lies in every horn. -/
lemma vx_mem_horn {n : ℕ} (hn : 2 ≤ n) (i k : Fin (n + 1)) :
    SSet.yonedaEquiv (vx.{u} k) ∈ (horn.{u} n i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  by_contra hc
  push Not at hc
  have key : ∀ j : Fin (n + 1), j ≠ i → j = k := fun j hj => by
    obtain ⟨t, ht⟩ := hc j hj
    rw [← ht]; rfl
  have h0 := key ⟨0, by omega⟩
  have h1 := key ⟨1, by omega⟩
  have h2 := key ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

/-- The vertex `k` through a horn. -/
noncomputable def vxH {n : ℕ} (hn : 2 ≤ n) (i k : Fin (n + 1)) : (Δ[0] : SSet.{u}) ⟶ (horn.{u} n i : SSet.{u}) :=
  Subcomplex.lift (vx k) (by rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]; exact vx_mem_horn hn i k)

/-- **Fillers of horns of dimension `≥ 2` stay in `EqArr(Y)`.** -/
lemma mem_eqArr_of_horn {n : ℕ} (hn : 2 ≤ n) {i : Fin (n + 1)} (a : (horn.{u} n i : SSet.{u}) ⟶ (EqArr (X := Y) : SSet.{u}))
    (σ : (Δ[n] : SSet.{u}) ⟶ pathObj Y) (h : (horn n i).ι ≫ σ = a ≫ (EqArr (X := Y)).ι) :
    SSet.yonedaEquiv σ ∈ (EqArr (X := Y)).obj _ :=
  mem_eqArr Y σ fun k => ⟨SSet.yonedaEquiv (vxH hn i k ≫ a), by
    change SSet.yonedaEquiv ((vxH hn i k ≫ a) ≫ (EqArr (X := Y)).ι) = _
    rw [Category.assoc, ← h, ← Category.assoc]
    rfl⟩

/-- **`EqArr(Y)` is a quasicategory.** -/
instance eqArr_quasicategory : (EqArr (X := Y) : SSet.{u}).Quasicategory := by
  constructor
  intro n i σ₀ h0 hn
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ (EqArr (X := Y)).ι)
  refine ⟨toEqArr Y σ (mem_eqArr_of_horn Y (by omega) σ₀ σ hσ.symm), ?_⟩
  rw [← cancel_mono (EqArr (X := Y)).ι, Category.assoc, toEqArr_ι, hσ]

lemma eqArr_ends_lift {n : ℕ} (i : Fin (n + 3)) (a : (horn.{u} (n + 2) i : SSet.{u}) ⟶ (EqArr (X := Y) : SSet.{u}))
    (b : (Δ[n + 2] : SSet.{u}) ⟶ Y ⊗ Y) (w : a ≫ (EqArr (X := Y)).ι ≫ ends Y = (horn (n + 2) i).ι ≫ b)
    (h0 : 0 < i) (hn : i < Fin.last (n + 2)) :
    ∃ l, (horn (n + 2) i).ι ≫ l = a ∧ l ≫ (EqArr (X := Y)).ι ≫ ends Y = b := by
  have hE := ends_innerFibration Y
  have : HasLiftingProperty (horn.{u} (n + 2) i).ι (ends Y) :=
    hE.mem _ (horn_ι_mem_innerHornInclusions h0 hn)
  have sq' : CommSq (a ≫ (EqArr (X := Y)).ι) (horn _ i).ι (ends Y) b := ⟨by rw [Category.assoc, w]⟩
  have hmem := mem_eqArr_of_horn Y (by omega) a sq'.lift sq'.fac_left
  refine ⟨toEqArr Y sq'.lift hmem, ?_, ?_⟩
  · rw [← cancel_mono (EqArr (X := Y)).ι, Category.assoc, toEqArr_ι, sq'.fac_left]
  · rw [← Category.assoc, toEqArr_ι, sq'.fac_right]

/-- **`(e₀, e₁) : EqArr(Y) → Y × Y` is an inner fibration.** -/
theorem eqArr_ends_innerFibration : InnerFibration ((EqArr (X := Y)).ι ≫ ends Y) := by
  constructor
  intro A B j hj
  cases hj with
  | intro i h0 hn =>
    constructor
    intro a b sq
    obtain ⟨l, h1, h2⟩ := eqArr_ends_lift Y i a b sq.w h0 hn
    exact ⟨⟨{ l := l, fac_left := h1, fac_right := h2 }⟩⟩

end EqArr


/-! ### The adjunction for restrictions along subcomplexes -/

section Adj

variable {X A' : SSet.{u}} (S : A'.Subcomplex) {n : ℕ} (K : (Δ[n] : SSet.{u}).Subcomplex)
  (a : (K : SSet.{u}) ⟶ mapObj A' X) (b : (Δ[n] : SSet.{u}) ⟶ mapObj (S : SSet.{u}) X)

open scoped Classical in
/-- The adjoint of a lifting problem for `X^{A'} → X^S` against `K ↪ Δ[n]`, on
`(S × Δ[n]) ∪ (A' × K)`. -/
noncomputable def gVal {U : SimplexCategoryᵒᵖ} (y : A'.obj U) (t : (Δ[n] : SSet.{u}).obj U)
    (h : t ∈ K.obj U ∨ y ∈ S.obj U) : X.obj U :=
  if ht : t ∈ K.obj U then ev (a.app U ⟨t, ht⟩) y else ev (b.app U t) ⟨y, h.resolve_left ht⟩

variable (w : a ≫ restr S.ι = K.ι ≫ b)
include w

lemma gVal_mem {U : SimplexCategoryᵒᵖ} (y : A'.obj U) (hy : y ∈ S.obj U) (t : (Δ[n] : SSet.{u}).obj U) (h) :
    gVal S K a b y t h = ev (b.app U t) ⟨y, hy⟩ := by
  unfold gVal
  split_ifs with ht
  · exact congrArg (fun F => ev (F.app U ⟨t, ht⟩) (⟨y, hy⟩ : (S : SSet.{u}).obj U)) w
  · rfl

lemma gVal_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (y : A'.obj U) (t : (Δ[n] : SSet.{u}).obj U)
    (h : t ∈ K.obj U ∨ y ∈ S.obj U) (h') :
    gVal S K a b (A'.map θ y) ((Δ[n] : SSet.{u}).map θ t) h' = X.map θ (gVal S K a b y t h) := by
  by_cases ht : t ∈ K.obj U
  · have ht' : (Δ[n] : SSet.{u}).map θ t ∈ K.obj V := K.map θ ht
    unfold gVal
    rw [dite_eq_left ht, dite_eq_left ht']
    have : a.app V ⟨_, ht'⟩ = (mapObj A' X).map θ (a.app U ⟨t, ht⟩) := NatTrans.naturality_apply a θ ⟨t, ht⟩
    rw [this, ev_map]
  · have hy := h.resolve_left ht
    have hy' : A'.map θ y ∈ S.obj V := S.map θ hy
    rw [gVal_mem S K a b w _ hy', gVal_mem S K a b w _ hy]
    have : b.app V ((Δ[n] : SSet.{u}).map θ t) = (mapObj (S : SSet.{u}) X).map θ (b.app U t) :=
      NatTrans.naturality_apply b θ t
    rw [this]
    exact ev_map θ (b.app U t) (⟨y, hy⟩ : (S : SSet.{u}).obj U)

omit w in
/-- The adjoint map on `(S × Δ[n]) ∪ (A' × K)`. -/
noncomputable def gAdj (w : a ≫ restr S.ι = K.ι ≫ b) : (S.unionProd K : SSet.{u}) ⟶ X where
  app U := ↾fun z => gVal S K a b z.1.1 z.1.2 ((Subcomplex.mem_unionProd_iff _ _ z.1).1 z.2)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z =>
    gVal_map S K a b w θ z.1.1 z.1.2 ((Subcomplex.mem_unionProd_iff _ _ z.1).1 z.2)
      ((Subcomplex.mem_unionProd_iff _ _ _).1 ((S.unionProd K).map θ z.2))

/-- **Currying back**: an extension `F` of the adjoint map solves the lifting problem. -/
lemma curry_lift (F : A' ⊗ (Δ[n] : SSet.{u}) ⟶ X) (hF : (S.unionProd K).ι ≫ F = gAdj S K a b w) :
    K.ι ≫ SSet.yonedaEquiv.symm F = a ∧ SSet.yonedaEquiv.symm F ≫ restr S.ι = b := by
  have hFv : ∀ {U : SimplexCategoryᵒᵖ} (y : A'.obj U) (t : (Δ[n] : SSet.{u}).obj U)
      (h : ((y, t) : (A' ⊗ Δ[n] : SSet.{u}).obj U) ∈ (S.unionProd K).obj U),
      F.app U (y, t) = gVal S K a b y t ((Subcomplex.mem_unionProd_iff _ _ _).1 h) :=
    fun y t h => congrArg (fun G => G.app _ ⟨(y, t), h⟩) hF
  constructor
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (A' ◁ stdSimplex.map (stdSimplex.objEquiv x.1)) ≫ F = a.app U x
    refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => ?_)
    have hmem : (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv t).op x.1 ∈ K.obj V := K.map _ x.2
    change F.app V (y, (stdSimplex.map (stdSimplex.objEquiv x.1)).app V t) = (a.app U x).app V (y, t)
    have ht : (stdSimplex.map (stdSimplex.objEquiv x.1)).app V t =
        (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv t).op x.1 := rfl
    rw [ht, hFv _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hmem)), ev_map_objEquiv]
    unfold gVal
    rw [dite_eq_left hmem]
    exact congrArg (fun f => ev f y) (NatTrans.naturality_apply a (stdSimplex.objEquiv t).op x)
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
    change (S.ι ▷ _) ≫ (A' ◁ stdSimplex.map (stdSimplex.objEquiv s)) ≫ F = b.app U s
    refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => ?_)
    change F.app V (y.1, (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv t).op s) = (b.app U s).app V (y, t)
    rw [hFv _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.2)), gVal_mem S K a b w _ y.2,
      ev_map_objEquiv]
    exact congrArg (fun f => ev f y) (NatTrans.naturality_apply b (stdSimplex.objEquiv t).op s)

end Adj


/-! ### Boundary lifting for `e₀` -/

section E0

/-- The horn `Λ^0[1] = {0} ⊆ Δ[1]`. -/
abbrev L0 : (Δ[1] : SSet.{u}).Subcomplex := horn 1 0

lemma L0_const {W : SimplexCategoryᵒᵖ} (s : (L0.{u} : SSet.{u}).obj W) (k : Fin (W.unop.len + 1)) :
    (stdSimplex.objEquiv s.1).toOrderHom k = 0 := by
  obtain ⟨j, hj, hjr⟩ := (mem_horn_iff_notMem_range (d := W.unop.len) s.1 0).1 s.2
  have hj1 : j = 1 := by
    apply Fin.ext
    have h1 := Fin.val_ne_of_ne hj
    have h2 : j.val < 2 := j.isLt
    change j.val = 1
    change j.val ≠ 0 at h1
    omega
  subst hj1
  by_contra hc
  apply hjr
  refine ⟨k, ?_⟩
  apply Fin.ext
  have := Fin.val_ne_of_ne hc
  have : ((stdSimplex.objEquiv s.1).toOrderHom k).val < 2 := ((stdSimplex.objEquiv s.1).toOrderHom k).isLt
  change ((stdSimplex.objEquiv s.1).toOrderHom k).val = 1
  simp at *
  omega

/-- The vertex `0` of `Λ^0[1]` in degree `U`. -/
def lpt (U : SimplexCategoryᵒᵖ) : (L0.{u} : SSet.{u}).obj U :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), by
    rw [mem_horn_iff_notMem_range (d := U.unop.len)]
    refine ⟨1, by decide, fun ⟨k, hk⟩ => ?_⟩
    have : (0 : Fin 2) = 1 := hk
    exact absurd this (by decide)⟩

lemma lpt_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) : (L0.{u} : SSet.{u}).map θ (lpt U) = lpt V := rfl

/-- `Y → Y^{Λ^0[1]}`, constant maps. -/
noncomputable def cY : Y ⟶ mapObj (L0.{u} : SSet.{u}) Y where
  app U := ↾fun y => snd _ _ ≫ SSet.yonedaEquiv.symm y
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun y => by
    change snd _ _ ≫ SSet.yonedaEquiv.symm (Y.map θ.unop.op y) =
      ((L0.{u} : SSet.{u}) ◁ stdSimplex.map θ.unop) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm y
    rw [← Category.assoc, whiskerLeft_snd, Category.assoc, yonedaEquiv_symm_naturality_left]

/-- Evaluation `Y^{Λ^0[1]} → Y` at the vertex. -/
noncomputable def dY : mapObj (L0.{u} : SSet.{u}) Y ⟶ Y where
  app U := ↾fun f => ev f (lpt U)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => by
    change ev ((mapObj (L0.{u} : SSet.{u}) Y).map θ f) (lpt V) = Y.map θ (ev f (lpt U))
    rw [← ev_map]
    rfl

lemma cY_dY : cY Y ≫ dY Y = 𝟙 Y :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => by
    change (SSet.yonedaEquiv.symm y).app U (idS U) = y
    rw [yonedaEquiv_symm_app]
    change Y.map (𝟙 _) y = y
    rw [Functor.map_id_apply])

lemma eval0_eq : eval Y 0 = restr (X := Y) (L0.{u}).ι ≫ dY Y :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => rfl)

lemma restr_L0 : restr (X := Y) (L0.{u}).ι = eval Y 0 ≫ cY Y := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ => ?_)
  change f.app W (s.1, t) = (SSet.yonedaEquiv.symm ((eval Y 0).app U f)).app W t
  rw [eval_app, Equiv.symm_apply_apply]
  change f.app W (s.1, t) = f.app W ((stdSimplex.map (SimplexCategory.const U.unop ⦋1⦌ 0)).app W t, t)
  congr 2
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact L0_const s k

variable [Y.Quasicategory]

/-- **`e₀ : EqArr(Y) → Y` lifts against `∂Δ[n] ↪ Δ[n]`.** -/
theorem eval0_boundary_lift (n : ℕ) (f : ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ (EqArr (X := Y) : SSet.{u}))
    (g : (Δ[n] : SSet.{u}) ⟶ Y) (w : f ≫ eqArrEval (X := Y) 0 = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ g) :
    ∃ l, (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ l = f ∧ l ≫ eqArrEval (X := Y) 0 = g := by
  rcases n with _ | m
  · let y := SSet.yonedaEquiv g
    let x : (EqArr (X := Y) : SSet.{u}) _⦋0⦌ := ⟨constPath y, constPath_mem y⟩
    refine ⟨SSet.yonedaEquiv.symm x, ?_, ?_⟩
    · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => absurd s.2 ?_)
      rw [mem_boundary_iff_notMem_range (d := U.unop.len)]
      rintro ⟨j, hj⟩
      exact hj ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact eval_constPath 0 y
  · have hn : 1 ≤ m + 1 := by omega
    have : InnerFibration (terminal.from Y) := (quasicategory_iff_innerFibration Y).1 inferInstance
    let Bn := (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex)
    let a : (Bn : SSet.{u}) ⟶ pathObj Y := f ≫ (EqArr (X := Y)).ι
    let b : (Δ[m + 1] : SSet.{u}) ⟶ mapObj (L0.{u} : SSet.{u}) Y := g ≫ cY Y
    have w' : a ≫ restr (X := Y) (L0.{u}).ι = Bn.ι ≫ b := by
      simp only [a, b]
      rw [restr_L0, Category.assoc, ← Category.assoc (EqArr (X := Y)).ι,
        show (EqArr (X := Y)).ι ≫ eval Y 0 = eqArrEval (X := Y) 0 from rfl, ← Category.assoc, w,
        Category.assoc]
    let φ := gAdj L0.{u} Bn a b w'
    -- the vertices of `Δ[m + 1]` lie in its boundary
    have hvB : ∀ k : Fin (m + 2), SSet.yonedaEquiv (vx.{u} k) ∈ Bn.obj _ := fun k => by
      rw [mem_boundary_iff_notMem_range]
      refine ⟨if k = 0 then 1 else 0, fun ⟨t, ht⟩ => ?_⟩
      have ht' : k = if k = 0 then 1 else 0 := ht
      split_ifs at ht' with hk
      · rw [hk] at ht'; exact absurd ht' (by simp)
      · exact hk ht'
    -- the prescribed edge is the vertex arrow at the vertex `0`
    let c0 : (Bn : SSet.{u}) _⦋0⦌ := ⟨SSet.yonedaEquiv (vx.{u} 0), hvB 0⟩
    let x0 := f.app _ c0
    have hex2 : (ExtremeEdge.ex.{u} 0 (m + 1)).2 ∈ Bn.obj _ :=
      ((Subcomplex.mem_unionProd_iff _ _ _).1 (ExtremeEdge.ex_mem hn 0)).resolve_right (by
        intro h
        exact absurd h (by
          rw [mem_horn_iff_notMem_range]
          push Not
          intro j hj
          refine ⟨j, ?_⟩
          apply Fin.ext
          change j.val = j.val
          rfl))
    have hc : (⟨(ExtremeEdge.ex.{u} 0 (m + 1)).2, hex2⟩ : (Bn : SSet.{u}) _⦋1⦌) =
        (Bn : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op c0 := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      ext t : 3
      rfl
    have hedge : vertexEdgeSimplex x0.1 = SSet.yonedaEquiv (ExtremeEdge.edgeA hn 0 ≫ φ) := by
      have hA : SSet.yonedaEquiv (ExtremeEdge.edgeA.{u} hn 0) = ⟨ExtremeEdge.ex 0 (m + 1), ExtremeEdge.ex_mem hn 0⟩ :=
        Subtype.ext (by
          change SSet.yonedaEquiv (ExtremeEdge.edgeA.{u} hn 0 ≫ (Subcomplex.unionProd _ _).ι) = _
          rw [ExtremeEdge.edgeA_ι, Equiv.apply_symm_apply])
      rw [SSet.yonedaEquiv_comp, hA]
      change vertexEdgeSimplex x0.1 = gVal L0.{u} Bn a b (ExtremeEdge.ex 0 (m + 1)).1 (ExtremeEdge.ex 0 (m + 1)).2
        ((Subcomplex.mem_unionProd_iff _ _ _).1 (ExtremeEdge.ex_mem hn 0))
      unfold gVal
      rw [dite_eq_left hex2]
      change vertexEdgeSimplex x0.1 = ((f.app _ ⟨_, hex2⟩).1).app _ ((ExtremeEdge.ex 0 (m + 1)).1, idS _)
      rw [hc, NatTrans.naturality_apply f]
      change x0.1.app _ (edgeSec.app _ (SSet.yonedaEquiv (𝟙 _))) =
        x0.1.app _ ((ExtremeEdge.ex 0 (m + 1)).1, (stdSimplex.map (SimplexCategory.σ (0 : Fin 1))).app _ (idS _))
      congr 1
      apply Prod.ext
      · apply stdSimplex.objEquiv.injective
        ext t : 3
        rfl
      · apply stdSimplex.objEquiv.injective
        ext t : 3
        exact Subsingleton.elim (α := Fin 1) _ _
    have he : IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv (ExtremeEdge.edgeA hn 0 ≫ φ))) :=
      MarkedRect.isEquivEdge_of_eq hedge (isEquivEdge_of_vertex Y x0)
    obtain ⟨gg, α, β, h1, h2, h3, h4, h5, h6⟩ := MarkedRect.inverse_data _ he
    obtain ⟨F, hF, -⟩ := ExtremeEdge.lift_zero (terminal.from Y) hn φ (terminal.from _) (terminal.hom_ext _ _)
      gg α β h1 h2 h3 h4 h5 h6
    obtain ⟨hl1, hl2⟩ := curry_lift L0.{u} Bn a b w' F hF
    let l0 : (Δ[m + 1] : SSet.{u}) ⟶ pathObj Y := SSet.yonedaEquiv.symm F
    have hmem : SSet.yonedaEquiv l0 ∈ (EqArr (X := Y)).obj _ :=
      mem_eqArr Y l0 fun k =>
        let vB : (Δ[0] : SSet.{u}) ⟶ (Bn : SSet.{u}) := Subcomplex.lift (vx k) (by
          rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]; exact hvB k)
        ⟨SSet.yonedaEquiv (vB ≫ f), by
          change SSet.yonedaEquiv ((vB ≫ f) ≫ (EqArr (X := Y)).ι) = _
          rw [Category.assoc, show f ≫ (EqArr (X := Y)).ι = a from rfl, ← hl1, ← Category.assoc, Subcomplex.lift_ι]⟩
    refine ⟨toEqArr Y l0 hmem, ?_, ?_⟩
    · rw [← cancel_mono (EqArr (X := Y)).ι, Category.assoc, toEqArr_ι]
      exact hl1
    · change (toEqArr Y l0 hmem ≫ (EqArr (X := Y)).ι) ≫ eval Y 0 = g
      rw [toEqArr_ι, eval0_eq, ← Category.assoc, hl2, Category.assoc, cY_dY, Category.comp_id]

lemma eval0_hasLiftingProperty (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (eqArrEval (X := Y) 0) :=
  ⟨fun {f g} sq => by
    obtain ⟨l, h1, h2⟩ := eval0_boundary_lift Y n f g sq.w
    exact ⟨⟨{ l := l, fac_left := h1, fac_right := h2 }⟩⟩⟩

/-- **`e₁ : EqArr(Y) → Y` lifts against `∂Δ[n] ↪ Δ[n]`**, by the opposite adapter. -/
lemma eval1_hasLiftingProperty (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (eqArrEval (X := Y) 1) := by
  rw [← hasLiftingProperty_boundary_op_iff]
  have e : Arrow.mk (opFunctor.map (eqArrEval (X := Y) 1)) ≅ Arrow.mk (eqArrEval (X := Y.op) 0) :=
    Arrow.isoMk (eqArrOpIso Y) (Iso.refl _) (by
      change (eqArrOpIso Y).hom ≫ eqArrEval (X := Y.op) 0 = opFunctor.map (eqArrEval (X := Y) 1) ≫ 𝟙 _
      rw [Category.comp_id, eqArrOpIso_eval]
      rfl)
  exact (HasLiftingProperty.iff_of_arrow_iso_right _ e).2 (eval0_hasLiftingProperty (Y.op) n)

lemma eval_hasLiftingProperty (i : Fin 2) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (eqArrEval (X := Y) i) := by
  fin_cases i
  · exact eval0_hasLiftingProperty Y n
  · exact eval1_hasLiftingProperty Y n

/-- **Each `eᵢ` has the right lifting property against every monomorphism.** -/
theorem eval_rlp_monomorphisms (i : Fin 2) : (MorphismProperty.monomorphisms SSet.{u}).rlp (eqArrEval (X := Y) i) := by
  have key := eval_hasLiftingProperty Y i
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact key n

end E0

end EqArrPow

end StableAdams.SectionedFibrationClassification
