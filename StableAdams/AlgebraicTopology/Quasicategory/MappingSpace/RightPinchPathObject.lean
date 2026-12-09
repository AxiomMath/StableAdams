module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightPinchCone
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.ExchangeIso
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.LastVertex
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.SliceEnrichment
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.MappingPathFibration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The path object `Z` and its trivial projection to `Map_D(x, y)`

`Z ⊆ C_y^{Δ[1]}` consists of the paths `λ` with `λ(1) = v` and `p λ(0) = x`. Projection
`a(λ) = p ∘ λ` lands in `Map_D(x, y)`, and lifts every monomorphism: a lifting problem for `a` along
`K ↪ L` transposes to a lifting problem against the right fibration `p` along the pushout-product of
`K ↪ L` with the right-anodyne vertex `{1} ↪ Δ[1]`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace RPinch

universe u

open SSet MappingSpace FunComplex PW MapPathT

variable {D : SSet.{u}} (x y : D _⦋0⦌)

/-- The constant `q`-simplex of `C_y` at the degenerate cone. -/
abbrev vq (U : SimplexCategoryᵒᵖ) : (CY y).obj U := (CY y).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (vcone y)

lemma py_vq (U : SimplexCategoryᵒᵖ) : (py y).app U (vq y U) = D.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y := by
  rw [NatTrans.naturality_apply]
  change D.map _ (D.map (ini 0).op (cst 1 y)) = _
  rw [map_cst]
  congr 1
  unfold MappingSpace.cst
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _,
    op_id, Functor.map_id_apply]

/-- **The path object `Z`**: paths in `C_y` ending at `v` and starting over `x`. -/
def Zs : (pathObj (CY y)).Subcomplex where
  obj U := {l | (eval (CY y) 1).app U l = vq y U ∧
    (py y).app U ((eval (CY y) 0).app U l) = D.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x}
  map {U V} θ l hl := by
    refine ⟨?_, ?_⟩
    · rw [NatTrans.naturality_apply, hl.1, ← Functor.map_comp_apply]
      rfl
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hl.2, ← Functor.map_comp_apply]
      rfl

lemma endIncl_braid (n : SimplexCategory) (a : Fin 2) :
    endIncl n a ≫ (β_ (SSet.stdSimplex.obj n) (Δ[1] : SSet.{u})).hom = vertexSection a n := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [endIncl, vertexSection]

lemma ysymm_const {n : ℕ} (z : D _⦋0⦌) :
    SSet.yonedaEquiv.symm (D.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op z) = (SSet.const z : (Δ[n] : SSet.{u}) ⟶ D) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

lemma vS_eval {B : SSet.{u}} {n : ℕ} (a : Fin 2) (l : (pathObj B) _⦋n⦌) :
    vertexSection a ⦋n⦌ ≫ (l : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ B) = SSet.yonedaEquiv.symm ((eval B a).app _ l) := by
  rw [FunComplex.eval_app, Equiv.symm_apply_apply]

lemma cst0 (z : D _⦋0⦌) : MappingSpace.cst 0 z = z := by
  unfold MappingSpace.cst
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _,
    op_id, Functor.map_id_apply]

lemma py_vcone : (py y).app _ (vcone y) = y := by
  change D.map (ini 0).op (MappingSpace.cst 1 y) = y
  rw [map_cst, cst0]

/-- **`a : Z → Map_D(x, y)`**, `λ ↦ p ∘ λ`. -/
def amap : (Zs x y : SSet.{u}) ⟶ FMap x y where
  app U := ↾fun l => ⟨(β_ _ _).hom ≫ (l.1 : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ CY y) ≫ py y, by
    obtain ⟨⟨n⟩⟩ := U
    let l' : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ CY y := l.1
    have e0 : vertexSection 0 ⦋n⦌ ≫ l' = SSet.yonedaEquiv.symm ((eval (CY y) 0).app _ l.1) := vS_eval 0 l.1
    have e1 : vertexSection 1 ⦋n⦌ ≫ l' = SSet.yonedaEquiv.symm ((eval (CY y) 1).app _ l.1) := vS_eval 1 l.1
    refine ⟨?_, ?_⟩
    · change endIncl ⦋n⦌ 0 ≫ (β_ _ _).hom ≫ l' ≫ py y = _
      rw [← Category.assoc, endIncl_braid, ← Category.assoc, e0, SSet.yonedaEquiv_symm_comp, l.2.2, ysymm_const]
    · change endIncl ⦋n⦌ 1 ≫ (β_ _ _).hom ≫ l' ≫ py y = _
      rw [← Category.assoc, endIncl_braid, ← Category.assoc, e1, SSet.yonedaEquiv_symm_comp, l.2.1, py_vq,
        ysymm_const]⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun l => Subtype.ext (by
    let l' : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ CY y := l.1
    change (β_ _ _).hom ≫ ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map θ.unop) ≫ l' ≫ py y =
      (SSet.stdSimplex.map θ.unop ▷ (Δ[1] : SSet.{u})) ≫ (β_ _ _).hom ≫ l' ≫ py y
    rw [reassoc_of% (BraidedCategory.braiding_naturality_left (SSet.stdSimplex.map θ.unop) (Δ[1] : SSet.{u}))])

lemma curry_post {K X E E' : SSet.{u}} (G : K ⊗ X ⟶ E) (q : E ⟶ E') :
    curryM (G ≫ q) = curryM G ≫ SliceEnrich.postMap K q := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => ?_)
  change (K ◁ SSet.yonedaEquiv.symm z) ≫ G ≫ q = ((K ◁ SSet.yonedaEquiv.symm z) ≫ G) ≫ q
  rw [Category.assoc]

lemma amap_incl : amap x y ≫ FMapIncl x y = (Zs x y).ι ≫ SliceEnrich.postMap Δ[1] (py y) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun l => ?_)
  let l' : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ CY y := l.1
  change (β_ _ _).hom ≫ (β_ _ _).hom ≫ l' ≫ py y = l' ≫ py y
  rw [SymmetricCategory.symmetry_assoc]

instance : Mono (FMapIncl x y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro f g h
  apply Subtype.ext
  have h' : (β_ (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj U.unop)).hom ≫ f.1 =
      (β_ (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj U.unop)).hom ≫ g.1 := h
  exact (cancel_epi _).1 h'

/-- `(v ▷ X) ≫ uncurry g` is `g` followed by evaluation at the last vertex. -/
lemma lastV_uncurry {B X : SSet.{u}} (g : X ⟶ pathObj B) :
    (MapOver.lastV.{u} 1 ▷ X) ≫ uncurryM g = snd _ _ ≫ g ≫ eval B 1 := by
  conv_rhs => rw [← curry_uncurry g]
  rw [curry_eval, const_lift_eq 1 (MapOver.lastV.{u} 1) lastV_yoneda, ← Category.assoc, ← Category.assoc]
  congr 1

/-- **`a` lifts every monomorphism** for a quasicategory `D`. -/
theorem amap_rlp_mono [Quasicategory D] : (monomorphisms SSet.{u}).rlp (amap x y) := by
  intro K L i hi
  have : Mono i := hi
  constructor
  intro φ ψ sq
  let v := MapOver.lastV.{u} 1
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) v i
  let Φ : (Δ[1] : SSet.{u}) ⊗ K ⟶ CY y := uncurryM (φ ≫ (Zs x y).ι)
  let Ψ : (Δ[1] : SSet.{u}) ⊗ L ⟶ D := uncurryM (ψ ≫ FMapIncl x y)
  let Vc : (Δ[0] : SSet.{u}) ⊗ L ⟶ CY y := SSet.const (vcone y)
  have hφ1 : φ ≫ (Zs x y).ι ≫ eval (CY y) 1 = SSet.const (vcone y) := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun k => ?_)
    exact (φ.app U k).2.1
  have w : (v ▷ K) ≫ Φ = ((Δ[0] : SSet.{u}) ◁ i) ≫ Vc := by
    change (v ▷ K) ≫ uncurryM (φ ≫ (Zs x y).ι) = _
    rw [lastV_uncurry, Category.assoc, hφ1, SSet.comp_const, SSet.comp_const]
  let top : sq₁₂.pt ⟶ CY y := sq₁₂.isPushout.desc Φ Vc w
  have hra : rightAnodyne sq₁₂.ι := rightAnodyne_pushoutObjObjι' sq₁₂ (MapOver.lastV_rightAnodyne 1)
  have := hra (py y) (py_rightFibration y)
  have hl : sq₁₂.inl ≫ sq₁₂.ι = (Δ[1] : SSet.{u}) ◁ i := sq₁₂.inl_ι
  have hr : sq₁₂.inr ≫ sq₁₂.ι = v ▷ L := sq₁₂.inr_ι
  have hpsi1 : ψ ≫ FMapIncl x y ≫ eval D 1 = SSet.const y := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
    obtain ⟨⟨n⟩⟩ := U
    have h := (ψ.app _ f).2.2
    let f' : SSet.stdSimplex.obj ⦋n⦌ ⊗ (Δ[1] : SSet.{u}) ⟶ D := (ψ.app _ f).1
    change SSet.yonedaEquiv (vertexSection 1 ⦋n⦌ ≫ (β_ _ _).hom ≫ f') = D.map _ y
    rw [← endIncl_braid]
    simp only [Category.assoc, SymmetricCategory.symmetry_assoc]
    rw [h]
    rfl
  have hw : top ≫ py y = sq₁₂.ι ≫ Ψ := by
    refine sq₁₂.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, sq₁₂.isPushout.inl_desc, ← Category.assoc, hl]
      change uncurryM (φ ≫ (Zs x y).ι) ≫ py y = ((Δ[1] : SSet.{u}) ◁ i) ≫ uncurryM (ψ ≫ FMapIncl x y)
      rw [← uncurry_comp, ← Category.assoc, ← sq.w, Category.assoc, amap_incl, ← Category.assoc,
        ← uncurry_curry (uncurryM (φ ≫ (Zs x y).ι) ≫ py y), curry_post, curry_uncurry, Category.assoc]
    · rw [← Category.assoc, sq₁₂.isPushout.inr_desc, ← Category.assoc, hr]
      change SSet.const (vcone y) ≫ py y = (v ▷ L) ≫ uncurryM (ψ ≫ FMapIncl x y)
      rw [lastV_uncurry, Category.assoc, hpsi1, SSet.const_comp, SSet.comp_const, py_vcone]
  let csq := CommSq.mk hw
  let Lf := csq.lift
  have hLt : sq₁₂.ι ≫ Lf = top := csq.fac_left
  have hLb : Lf ≫ py y = Ψ := csq.fac_right
  have hpsi0 : ψ ≫ FMapIncl x y ≫ eval D 0 = SSet.const x := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
    obtain ⟨⟨n⟩⟩ := U
    have h := (ψ.app _ f).2.1
    let f' : SSet.stdSimplex.obj ⦋n⦌ ⊗ (Δ[1] : SSet.{u}) ⟶ D := (ψ.app _ f).1
    change SSet.yonedaEquiv (vertexSection 0 ⦋n⦌ ≫ (β_ _ _).hom ≫ f') = D.map _ x
    rw [← endIncl_braid]
    simp only [Category.assoc, SymmetricCategory.symmetry_assoc]
    rw [h]
    rfl
  have hc1 : curryM Lf ≫ eval (CY y) 1 = SSet.const (vcone y) := by
    rw [curry_eval, const_lift_eq 1 v lastV_yoneda, Category.assoc, ← hr, Category.assoc, hLt,
      sq₁₂.isPushout.inr_desc]
    rfl
  have hc0 : curryM Lf ≫ eval (CY y) 0 ≫ py y = SSet.const x := by
    rw [← Category.assoc, curry_eval, Category.assoc, hLb]
    change _ ≫ uncurryM (ψ ≫ FMapIncl x y) = _
    rw [← curry_eval, curry_uncurry, Category.assoc, hpsi0]
  let l : L ⟶ (Zs x y : SSet.{u}) := Subcomplex.lift (curryM Lf) (by
    rintro U _ ⟨s, rfl⟩
    exact ⟨congrArg (fun F => F.app U s) hc1, congrArg (fun F => F.app U s) hc0⟩)
  have hlι : l ≫ (Zs x y).ι = curryM Lf := rfl
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← cancel_mono (Zs x y).ι, Category.assoc, hlι, curryM_comp, ← hl, Category.assoc, hLt,
      sq₁₂.isPushout.inl_desc]
    exact curry_uncurry _
  · rw [← cancel_mono (FMapIncl x y), Category.assoc, amap_incl, ← Category.assoc, hlι, ← curry_post, hLb]
    exact curry_uncurry _

end RPinch

end StableAdams.SectionedFibrationClassification
