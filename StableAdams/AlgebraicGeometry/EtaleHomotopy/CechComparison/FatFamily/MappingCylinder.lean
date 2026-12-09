module

import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.FatSimplex
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingCylinder
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ingredients of the degreewise fat/thin comparison

For a bisimplicial set `Y` (horizontal index `k`):

* `cylFun`, the map of mapping cylinders induced by a commutative square, and
  `MC k = Cyl (fatπ k)` with its cosimplicial structure `mcMap`;
* `fatEval f k : Y_k ⊗ (‖Δ[k]‖ ⊗ L) ⟶ E`, `(y, (θ, s), l) ↦ f_i(θ^* y, s, l)`, for a fat family
  `f` compatible along injective maps;
* `latch Y k ⊆ Y_k`, the horizontally degenerate part (the latching object);
* `stageSub Y K k`, the subcomplex of `Y_k ⊗ (MC k ⊗ L)` on which a stage is prescribed.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace FatReal

open Fat

/-! ### Maps of mapping cylinders -/

section CylFun

variable {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
  (w : a ≫ p' = p ≫ b)

/-- The map of cylinders on simplices. -/
def cylFunApp {m : SimplexCategoryᵒᵖ} (c : CylObj p m) : CylObj p' m :=
  match c with
  | Sum.inl z => Sum.inl ⟨(a.app m z.1.1, z.1.2), z.2⟩
  | Sum.inr y => Sum.inr (b.app m y)

include w in
lemma cylFunApp_map {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (c : CylObj p m) :
    cylFunApp a b (cylMap p φ c) = cylMap p' φ (cylFunApp a b c) := by
  rcases c with z | y
  · by_cases h : IsOne ((Δ[1] : SSet.{u}).map φ z.1.2)
    · rw [cylMap_inl_of_isOne p φ z h]
      change Sum.inr _ = cylMap p' φ (Sum.inl ⟨(a.app m z.1.1, z.1.2), z.2⟩)
      rw [cylMap_inl_of_isOne p' φ _ h]
      congr 1
      have hw := ConcreteCategory.congr_hom (NatTrans.congr_app w m) z.1.1
      change b.app m' (Y.map φ (p.app m z.1.1)) = Y'.map φ (p'.app m (a.app m z.1.1))
      rw [NatTrans.naturality_apply b φ]
      exact congrArg (Y'.map φ) hw.symm
    · rw [cylMap_inl_of_not_isOne p φ z h]
      change Sum.inl _ = cylMap p' φ (Sum.inl ⟨(a.app m z.1.1, z.1.2), z.2⟩)
      rw [cylMap_inl_of_not_isOne p' φ _ h]
      congr 1
      exact Subtype.ext (Prod.ext (NatTrans.naturality_apply a φ z.1.1) rfl)
  · exact congrArg Sum.inr (NatTrans.naturality_apply b φ y)

/-- **The map of mapping cylinders** induced by a commutative square. -/
def cylFun : Cyl p ⟶ Cyl p' where
  app m := TypeCat.ofHom fun c => cylFunApp (p := p) (p' := p') a b c
  naturality _ _ φ := by
    ext c
    exact cylFunApp_map a b w φ c

lemma cylFun_inl {m : SimplexCategoryᵒᵖ} (z : {z : X.obj m × (Δ[1] : SSet.{u}).obj m // ¬ IsOne z.2}) :
    (cylFun a b w).app m (Sum.inl z) = Sum.inl ⟨(a.app m z.1.1, z.1.2), z.2⟩ := rfl

lemma cylFun_inr {m : SimplexCategoryᵒᵖ} (y : Y.obj m) :
    (cylFun a b w).app m (Sum.inr y) = Sum.inr (b.app m y) := rfl

@[reassoc]
lemma cylFun_cylR : cylFun a b w ≫ cylR p' = cylR p ≫ b := by
  ext m c
  rcases c with z | y
  · change p'.app m (a.app m z.1.1) = b.app m (p.app m z.1.1)
    rw [← NatTrans.comp_app_apply, w, NatTrans.comp_app_apply]
  · rfl

@[reassoc]
lemma cylQ_cylFun : cylQ p ≫ cylFun a b w = (a ▷ Δ[1]) ≫ cylQ p' := by
  ext m ⟨x, t⟩
  change cylFunApp a b (cylQApp p x t) = cylQApp p' (a.app m x) t
  by_cases h : IsOne t
  · rw [cylQApp_of_isOne p _ h, cylQApp_of_isOne p' _ h]
    change Sum.inr (b.app m (p.app m x)) = Sum.inr (p'.app m (a.app m x))
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, w]
  · rw [cylQApp_of_not_isOne p _ h, cylQApp_of_not_isOne p' _ h]
    rfl

@[reassoc]
lemma cylIn_cylFun : cylIn p ≫ cylFun a b w = b ≫ cylIn p' := rfl

end CylFun

/-! ### The cylinders of the fat simplices -/

/-- `MC k = Cyl (‖Δ[k]‖ ⟶ Δ[k])`. -/
abbrev MC (k : ℕ) : SSet.{u} := Cyl (fatπ.{u} k)

/-- The cosimplicial structure of `MC`. -/
def mcMap {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) : MC.{u} k ⟶ MC k' :=
  cylFun (fatMap α) (SSet.stdSimplex.map α) (fatMap_fatπ α)

lemma mcMap_inl {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) {m : SimplexCategoryᵒᵖ}
    (z : {z : (fatΔ.{u} k).obj m × (Δ[1] : SSet.{u}).obj m // ¬ IsOne z.2}) :
    (mcMap α).app m (Sum.inl z) =
      (Sum.inl ⟨((fatMap α).app m z.1.1, z.1.2), z.2⟩ : CylObj (fatπ k') m) := (rfl)

lemma mcMap_inr {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) {m : SimplexCategoryᵒᵖ} (r : (Δ[k] : SSet.{u}).obj m) :
    (mcMap α).app m (Sum.inr r) =
      (Sum.inr ((SSet.stdSimplex.map α).app m r) : CylObj (fatπ k') m) := (rfl)

lemma mcMap_id (k : ℕ) : mcMap.{u} (𝟙 ⦋k⦌) = 𝟙 _ := by
  ext m c
  rcases c with z | y
  · change (Sum.inl ⟨((fatMap (𝟙 ⦋k⦌)).app m z.1.1, z.1.2), z.2⟩ : CylObj (fatπ k) m) = Sum.inl z
    rw [fatMap_id]
    rfl
  · change (Sum.inr ((SSet.stdSimplex.map (𝟙 ⦋k⦌)).app m y) : CylObj (fatπ k) m) = Sum.inr y
    rw [CategoryTheory.Functor.map_id]
    rfl

lemma mcMap_comp {k k' k'' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) (β : ⦋k'⦌ ⟶ ⦋k''⦌) :
    mcMap.{u} (α ≫ β) = mcMap α ≫ mcMap β := by
  ext m c
  rcases c with z | y
  · change (Sum.inl ⟨((fatMap (α ≫ β)).app m z.1.1, z.1.2), z.2⟩ : CylObj (fatπ k'') m) = _
    rw [fatMap_comp]
    rfl
  · change (Sum.inr ((SSet.stdSimplex.map (α ≫ β)).app m y) : CylObj (fatπ k'') m) = _
    rw [CategoryTheory.Functor.map_comp]
    rfl

lemma mcMap_comp_apply {k k' k'' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) (β : ⦋k'⦌ ⟶ ⦋k''⦌)
    {m : SimplexCategoryᵒᵖ} (c : (MC.{u} k).obj m) :
    (mcMap β).app m ((mcMap α).app m c) = (mcMap (α ≫ β)).app m c := by
  rw [mcMap_comp]
  rfl

@[reassoc]
lemma mcMap_cylR {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) :
    mcMap.{u} α ≫ cylR (fatπ k') = cylR (fatπ k) ≫ SSet.stdSimplex.map α :=
  cylFun_cylR _ _ (fatMap_fatπ α)

/-- The prescribed part `‖∂Δ[k]‖ ⊗ Δ[1] ∪ ∂Δ[k] ∪ ‖Δ[k]‖ ⊗ {0}` of `MC k`. -/
abbrev mcN (k : ℕ) : (MC.{u} k).Subcomplex :=
  cylSub (fatπ k) (fatBd k) (∂Δ[k]) le_rfl ⊔ cylBot (fatπ k)

/-! ### Fat evaluation -/

variable {Y : SimplicialObject SSet.{u}} {L E : SSet.{u}}

/-- The value of a fat family at a fat simplex. -/
def fatEvalApp (f : FatFam Y L E) (k : ℕ) {m : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj m)
    (x : FS k m.unop) (l : L.obj m) : E.obj m :=
  (f x.i).app m ((Y.map x.θ.op).app m y, (stdSimplex.objEquiv.symm x.s, l))

lemma fatEvalApp_mono (f : FatFam Y L E) (hf : CompatAll f) {k i j : ℕ} {m : SimplexCategoryᵒᵖ}
    (y : (Y.obj (op ⦋k⦌)).obj m) (θ : ⦋i⦌ ⟶ ⦋k⦌) (μ : ⦋j⦌ ⟶ ⦋i⦌) [Mono μ] (e : m.unop ⟶ ⦋j⦌)
    (l : L.obj m) :
    (f i).app m ((Y.map θ.op).app m y, (stdSimplex.objEquiv.symm (e ≫ μ), l)) =
      (f j).app m ((Y.map (μ ≫ θ).op).app m y, (stdSimplex.objEquiv.symm e, l)) := by
  let z : (Y.obj (op ⦋i⦌) ⊗ (Δ[j] ⊗ L)).obj m :=
    ((Y.map θ.op).app m y, (stdSimplex.objEquiv.symm e, l))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hf (i + 1) μ (Nat.lt_succ_self i)) m) z
  rw [stdSimplex.objEquiv_symm_comp]
  refine h.symm.trans ?_
  change (f j).app m ((Y.map μ.op).app m ((Y.map θ.op).app m y), _) = _
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

lemma fatEvalApp_natural (f : FatFam Y L E) (hf : CompatAll f) {k : ℕ} {m m' : SimplexCategoryᵒᵖ}
    (φ : m ⟶ m') (y : (Y.obj (op ⦋k⦌)).obj m) (x : FS k m.unop) (l : L.obj m) :
    fatEvalApp f k ((Y.obj (op ⦋k⦌)).map φ y) (FS.act φ.unop x) (L.map φ l) =
      E.map φ (fatEvalApp f k y x l) := by
  let z : (Y.obj (op ⦋x.i⦌) ⊗ (Δ[x.i] ⊗ L)).obj m :=
    ((Y.map x.θ.op).app m y, (stdSimplex.objEquiv.symm x.s, l))
  have h := NatTrans.naturality_apply (f x.i) φ z
  have hz : ((Y.obj (op ⦋x.i⦌) ⊗ (Δ[x.i] ⊗ L)).map φ z) =
      (((Y.map x.θ.op).app m' ((Y.obj (op ⦋k⦌)).map φ y),
        (stdSimplex.objEquiv.symm (factorThruImage (φ.unop ≫ x.s) ≫ image.ι (φ.unop ≫ x.s)),
          L.map φ l)) : (Y.obj (op ⦋x.i⦌) ⊗ (Δ[x.i] ⊗ L)).obj m') :=
    Prod.ext (by exact (NatTrans.naturality_apply (Y.map x.θ.op) φ y).symm)
      (Prod.ext (by change stdSimplex.objEquiv.symm (φ.unop ≫ x.s) = _; rw [image.fac]) rfl)
  exact (fatEvalApp_mono f hf _ x.θ (image.ι _) (factorThruImage _) _).symm.trans
    ((congrArg ((f x.i).app m') hz).symm.trans h)

/-! ### The latching object -/

variable (Y) in
/-- **The latching object** `L_k Y ⊆ Y_k`: the horizontally degenerate simplices. -/
def latch (k : ℕ) : (Y.obj (op ⦋k⦌)).Subcomplex where
  obj n := {y | ∃ (j : ℕ) (_ : j < k) (ε : ⦋k⦌ ⟶ ⦋j⦌) (z : (Y.obj (op ⦋j⦌)).obj n),
    y = (Y.map ε.op).app n z}
  map {n n'} φ := by
    rintro _ ⟨j, hj, ε, z, rfl⟩
    exact ⟨j, hj, ε, (Y.obj (op ⦋j⦌)).map φ z, (NatTrans.naturality_apply (Y.map ε.op) φ z).symm⟩

variable (Y) in
/-- **The stage subcomplex** `L_k Y ⊗ (MC k ⊗ L) ∪ Y_k ⊗ (mcN k ⊗ L ∪ MC k ⊗ K)`. -/
abbrev stageSub (K : L.Subcomplex) (k : ℕ) : (Y.obj (op ⦋k⦌) ⊗ (MC.{u} k ⊗ L)).Subcomplex :=
  (latch Y k).unionProd ((mcN k).unionProd K)

end FatReal

end StableAdams.EtaleHomotopyType
