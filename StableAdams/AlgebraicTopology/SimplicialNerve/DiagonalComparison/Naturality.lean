module

public import StableAdams.AlgebraicTopology.SimplicialNerve.ConstantEnrichment
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ChainFunctorEquiv
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ComparisonMap
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The diagonal-to-coherent-nerve comparison: naturality, objects and the discrete case

`η_C : D(C) → N_hc C` is natural in enriched functors, sends the constant identity chain at an object
to the constant coherent simplex, and for a constant enrichment of an ordinary category `B` it is
the inverse of `N_hc B ≅ N B` after `D(B) = N B`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v u

open SSet Binerve CoCart DiscreteHc

variable {O : Type u} [EnrichedCategory SSet.{v} O] {n : ℕ}

lemma phiApp_genT (X : ComposableArrows (Lvl O n) n) (r : Fin n) :
    phiApp X (genT.{v} r) = X.map (homOfLE (Fin.castSucc_le_succ r)) := by
  change (chain X (genT.{v} r)).map' r.val (r.val + 1) (by omega) r.isLt = _
  unfold chain
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r.val r.isLt]
  change (EnrichedCategory.Hom (V := SSet.{v}) _ _).map (stdSimplex.objEquiv (extT (genT.{v} r) r)).op _ = _
  rw [extT_genT, Equiv.apply_symm_apply, op_id, Functor.map_id_apply]

/-! ### Naturality in enriched functors -/

variable {O' : Type u} [EnrichedCategory SSet.{v} O']

/-- The level functor `C_p → C'_p` of an enriched functor. -/
def lvlFun (H : EnrichedFunctor SSet.{v} O O') (p : ℕ) : Lvl O p ⥤ Lvl O' p where
  obj a := ⟨H.obj a.as⟩
  map {a b} f := (H.map a.as b.as).app _ f
  map_id a := ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_id a.as) _) PUnit.unit
  map_comp {a b c} f g := ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_comp a.as b.as c.as) _)
    ((f, g) : ((EnrichedCategory.Hom (V := SSet.{v}) a.as b.as) ⊗ (EnrichedCategory.Hom (V := SSet.{v}) b.as c.as) :
      SSet.{v}).obj _)

lemma lvlMap_lvlFun (H : EnrichedFunctor SSet.{v} O O') {p p' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌) :
    lvlMap θ ⋙ lvlFun H p' = lvlFun H p ⋙ lvlMap θ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (NatTrans.naturality_apply (H.map a.as b.as) θ.op f)

/-- **`D` of an enriched functor**: apply the level functors. -/
def DMap (H : EnrichedFunctor SSet.{v} O O') : D O ⟶ D O' where
  app N := ↾fun X => (X : ComposableArrows (Lvl O N.unop.len) N.unop.len) ⋙ lvlFun H N.unop.len
  naturality N N' f := by
    ext X
    exact congrArg (fun K => (SimplexCategory.toCat.map f.unop).toFunctor ⋙
      (X : ComposableArrows (Lvl O N.unop.len) N.unop.len) ⋙ K) (lvlMap_lvlFun H f.unop)

lemma phi_comp (H : EnrichedFunctor SSet.{v} O O') (X : ComposableArrows (Lvl O n) n) :
    phi (X ⋙ lvlFun H n) = (phi X).comp SSet.{v} H := by
  rw [← phi_psi ((phi X).comp SSet.{v} H)]
  congr 1
  refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (H.map _ _).app _ (X.map (homOfLE _)) = (H.map _ _).app _ (phiApp X (genT.{v} ⟨r, hr⟩))
  rw [phiApp_genT]

/-- **`η` is natural in enriched functors.** -/
theorem eta_natural (H : EnrichedFunctor SSet.{v} O O') : eta ≫ DiscreteHc.hcMap H = DMap H ≫ eta := by
  ext N X
  exact (congrArg (fun F => (theta.{v} N.unop.len).comp SSet.{v} F)
    (phi_comp H (X : ComposableArrows (Lvl O N.unop.len) N.unop.len))).symm

/-! ### Chosen objects -/

/-- The constant identity chain at an object. -/
def constChain (x : O) (n : ℕ) : ComposableArrows (Lvl O n) n := (Functor.const _).obj ⟨x⟩

/-- The constant coherent simplex at an object. -/
def constSimplex (x : O) (n : ℕ) : EnrichedFunctor SSet.{v} (Binerve.T.{v} n) O where
  obj _ := x
  map _ _ := toUnit _ ≫ eId SSet.{v} x
  map_id a := by
    rw [← Category.assoc, toUnit_unique (eId SSet.{v} a ≫ toUnit _) (𝟙 _), Category.id_comp]
  map_comp a c b := by
    ext U ⟨y, z⟩
    exact (lid_comp _ _).symm

/-- **A chosen object gives the constant coherent simplex.** -/
theorem eta_constChain (x : O) (N : SimplexCategoryᵒᵖ) :
    eta.app N (constChain x N.unop.len) = constSimplex x N.unop.len := by
  obtain ⟨⟨m⟩⟩ := N
  refine EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun a b => ?_
  change ((theta.{v} m).comp SSet.{v} (phi (constChain x m))).map a b ≫ 𝟙 _ = _
  rw [Category.comp_id]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
  obtain ⟨⟨q⟩⟩ := U
  change phiApp (constChain x m) (((theta.{v} m).map a b).app _ y) = lid q x
  unfold phiApp chain
  have hb : ∀ (σ : (Δ[m] : SSet.{v}).obj (Opposite.op ⦋q⦌)) (r : Fin m), resA (constChain x m) σ r = 𝟙 _ := by
    intro σ r
    exact (NatTrans.naturality_apply (eId SSet.{v} x) (stdSimplex.objEquiv σ).op PUnit.unit).symm
  rw [mk_map_congr _ _ (fun _ => 𝟙 _) _ _ _ fun r _ _ => hb _ r]
  have hc : ComposableArrows.mkOfObjOfMapSucc (chObj (constChain x m) q) (fun _ => 𝟙 _) =
      (Functor.const _).obj (⟨x⟩ : Lvl O q) := by
    refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
    refine (ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r hr).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h3 := Functor.congr_hom hc (homOfLE (((theta.{v} m).map a b).app _ y).2)
  exact h3.trans ((Category.id_comp _).trans (Category.comp_id _))

/-! ### The constant discrete enrichment -/

end FreeChain

end StableAdams.SectionedFibrationClassification
