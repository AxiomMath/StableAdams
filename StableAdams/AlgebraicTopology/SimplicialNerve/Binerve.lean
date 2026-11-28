module

public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Aesop.BuiltinRules
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Simplicial categories with a fixed object set: levels, binerve, components, coherent nerve

For a simplicial category `C` (objects `O`, simplicial sets `C(a, b)`, simplicial composition and
strict identities): the level categories `C_p` (arrows `C(a, b)_p`, pointwise composition,
degenerate identities); the bisimplicial set `B(C)_{p,q} = N_q(C_p)` and its diagonal `D(C)`; the
component quotients `π₀ C(a, b)` with the induced composition and the groupoidal condition; the
coherent nerve `N_hc C_n = Fun_sSet(T[n], C)` with `T[n]` the endpoint-subset thickening of
`Fin (n + 1)` (transported by `i ↦ ULift.up i`).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace Binerve

universe v u

open SSet

variable (O : Type u) [EnrichedCategory SSet.{v} O]

/-! ### The level categories `C_p` -/

/-- The objects of the level category `C_p`. -/
structure Lvl (p : ℕ) where
  /-- the underlying object -/
  as : O

variable {O}

/-- The identity arrow of `C_p`: the degenerate identity `p`-simplex. -/
def lid (p : ℕ) (a : O) : (EnrichedCategory.Hom a a : SSet.{v}).obj (op ⦋p⦌) :=
  (eId SSet.{v} a).app (op ⦋p⦌) PUnit.unit

/-- Pointwise composition in degree `p`. -/
def lcomp (p : ℕ) {a b c : O} (f : (EnrichedCategory.Hom a b : SSet.{v}).obj (op ⦋p⦌))
    (g : (EnrichedCategory.Hom b c : SSet.{v}).obj (op ⦋p⦌)) : (EnrichedCategory.Hom a c : SSet.{v}).obj (op ⦋p⦌) :=
  (eComp SSet.{v} a b c).app (op ⦋p⦌) (f, g)

lemma lid_comp (p : ℕ) {a b : O} (f : (EnrichedCategory.Hom a b : SSet.{v}).obj (op ⦋p⦌)) :
    lcomp p (lid p a) f = f :=
  congrArg (fun F => F.app (op ⦋p⦌) f) (e_id_comp SSet.{v} a b)

lemma lcomp_id (p : ℕ) {a b : O} (f : (EnrichedCategory.Hom a b : SSet.{v}).obj (op ⦋p⦌)) :
    lcomp p f (lid p b) = f :=
  congrArg (fun F => F.app (op ⦋p⦌) f) (e_comp_id SSet.{v} a b)

lemma lcomp_assoc (p : ℕ) {a b c d : O} (f : (EnrichedCategory.Hom a b : SSet.{v}).obj (op ⦋p⦌))
    (g : (EnrichedCategory.Hom b c : SSet.{v}).obj (op ⦋p⦌)) (h : (EnrichedCategory.Hom c d : SSet.{v}).obj (op ⦋p⦌)) :
    lcomp p (lcomp p f g) h = lcomp p f (lcomp p g h) :=
  congrArg (fun F => F.app (op ⦋p⦌) (f, (g, h))) (e_assoc SSet.{v} a b c d)

/-- **The level category `C_p`.** -/
instance (p : ℕ) : Category.{v} (Lvl O p) where
  Hom a b := (EnrichedCategory.Hom a.as b.as : SSet.{v}).obj (op ⦋p⦌)
  id a := lid p a.as
  comp f g := lcomp p f g
  id_comp f := lid_comp p f
  comp_id f := lcomp_id p f
  assoc f g h := lcomp_assoc p f g h

lemma lvl_hom (p : ℕ) (a b : Lvl O p) : (a ⟶ b) = (EnrichedCategory.Hom a.as b.as : SSet.{v}).obj (op ⦋p⦌) := rfl

/-- The simplicial operator `θ^* : C_p → C_{p'}`, identity on objects. -/
def lvlMap {p p' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌) : Lvl O p ⥤ Lvl O p' where
  obj a := ⟨a.as⟩
  map {a b} f := (EnrichedCategory.Hom a.as b.as : SSet.{v}).map θ.op f
  map_id a := (NatTrans.naturality_apply (eId SSet.{v} a.as) θ.op PUnit.unit).symm
  map_comp {a b c} f g := (NatTrans.naturality_apply (eComp SSet.{v} a.as b.as c.as) θ.op
    ((f, g) : ((EnrichedCategory.Hom a.as b.as : SSet.{v}) ⊗ EnrichedCategory.Hom b.as c.as).obj (op ⦋p⦌))).symm

lemma lvlMap_id (p : ℕ) : lvlMap (O := O) (𝟙 ⦋p⦌) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    change (EnrichedCategory.Hom a.as b.as : SSet.{v}).map (𝟙 ⦋p⦌).op f = f
    rw [op_id, Functor.map_id_apply]

lemma lvlMap_comp {p p' p'' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌) (θ' : ⦋p''⦌ ⟶ ⦋p'⦌) :
    lvlMap (O := O) (θ' ≫ θ) = lvlMap θ ⋙ lvlMap θ' :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    change (EnrichedCategory.Hom a.as b.as : SSet.{v}).map (θ' ≫ θ).op f =
      (EnrichedCategory.Hom a.as b.as : SSet.{v}).map θ'.op ((EnrichedCategory.Hom a.as b.as : SSet.{v}).map θ.op f)
    rw [op_comp, Functor.map_comp_apply]

/-! ### The binerve and its diagonal -/

variable (O)

/-- **The bisimplicial set `B(C)_{p,q} = N_q(C_p)`**: `p` is the enriched degree, `q` the nerve degree. -/
def B : SimplexCategoryᵒᵖ ⥤ SSet.{max u v} where
  obj p := nerve (Lvl O p.unop.len)
  map θ := nerveMap (lvlMap θ.unop)
  map_id p := by
    change nerveMap (lvlMap (𝟙 ⦋p.unop.len⦌)) = _
    rw [lvlMap_id]
    rfl
  map_comp θ θ' := by
    change nerveMap (lvlMap (θ'.unop ≫ θ.unop)) = _
    rw [lvlMap_comp]
    rfl

/-- The diagonal of a bisimplicial set. -/
def diag (X : SimplexCategoryᵒᵖ ⥤ SSet.{max u v}) : SSet.{max u v} where
  obj n := (X.obj n).obj n
  map θ := (X.obj _).map θ ≫ (X.map θ).app _
  map_id n := by
    rw [CategoryTheory.Functor.map_id, X.map_id, NatTrans.id_app, Category.comp_id]
  map_comp θ θ' := by
    rw [Functor.map_comp, X.map_comp, NatTrans.comp_app]
    have := (X.map θ).naturality θ'
    simp only [Category.assoc]
    rw [← Category.assoc ((X.obj _).map θ') ((X.map θ).app _), this]
    simp only [Category.assoc]

/-- **`D(C) = diag B(C)`.** -/
def D : SSet.{max u v} := diag.{v, u} (B O)

lemma D_obj (n : SimplexCategoryᵒᵖ) : (D O).obj n = (nerve (Lvl O n.unop.len)).obj n := rfl

/-! ### Components -/

variable {O}

/-- `π₀ C(a, b)`: vertices modulo the equivalence relation generated by edges. -/
abbrev π₀Hom (a b : O) : Type v := SSet.π₀ (EnrichedCategory.Hom a b : SSet.{v})

/-- **Composites of edges are edges**: `(e, e')` composes to an edge from `x ∘ y` to `x' ∘ y'`. -/
def compEdge {a b c : O} {x x' : (EnrichedCategory.Hom a b : SSet.{v}) _⦋0⦌}
    {y y' : (EnrichedCategory.Hom b c : SSet.{v}) _⦋0⦌} (e : SSet.Edge x x') (e' : SSet.Edge y y') :
    SSet.Edge (lcomp 0 x y) (lcomp 0 x' y') :=
  SSet.Edge.mk ((eComp SSet.{v} a b c).app (op ⦋1⦌)
      ((e.edge, e'.edge) : ((EnrichedCategory.Hom a b : SSet.{v}) ⊗ EnrichedCategory.Hom b c).obj (op ⦋1⦌)))
    (by
      have h := NatTrans.naturality_apply (eComp SSet.{v} a b c) (SimplexCategory.δ 1).op
        ((e.edge, e'.edge) : ((EnrichedCategory.Hom a b : SSet.{v}) ⊗ EnrichedCategory.Hom b c).obj (op ⦋1⦌))
      refine h.symm.trans ?_
      change (eComp SSet.{v} a b c).app (op ⦋0⦌)
        (((EnrichedCategory.Hom a b : SSet.{v}).δ 1 e.edge, (EnrichedCategory.Hom b c : SSet.{v}).δ 1 e'.edge)) = _
      rw [e.src_eq, e'.src_eq]; rfl)
    (by
      have h := NatTrans.naturality_apply (eComp SSet.{v} a b c) (SimplexCategory.δ 0).op
        ((e.edge, e'.edge) : ((EnrichedCategory.Hom a b : SSet.{v}) ⊗ EnrichedCategory.Hom b c).obj (op ⦋1⦌))
      refine h.symm.trans ?_
      change (eComp SSet.{v} a b c).app (op ⦋0⦌)
        (((EnrichedCategory.Hom a b : SSet.{v}).δ 0 e.edge, (EnrichedCategory.Hom b c : SSet.{v}).δ 0 e'.edge)) = _
      rw [e.tgt_eq, e'.tgt_eq]; rfl)

lemma comp_edge_left {a b c : O} {x x' : (EnrichedCategory.Hom a b : SSet.{v}) _⦋0⦌}
    (e : SSet.Edge x x') (g : (EnrichedCategory.Hom b c : SSet.{v}) _⦋0⦌) :
    Nonempty (SSet.Edge (lcomp 0 x g) (lcomp 0 x' g)) :=
  ⟨compEdge e (SSet.Edge.id g)⟩

lemma comp_edge_right {a b c : O} (f : (EnrichedCategory.Hom a b : SSet.{v}) _⦋0⦌)
    {y y' : (EnrichedCategory.Hom b c : SSet.{v}) _⦋0⦌} (e : SSet.Edge y y') :
    Nonempty (SSet.Edge (lcomp 0 f y) (lcomp 0 f y')) :=
  ⟨compEdge (SSet.Edge.id f) e⟩

/-- **Composition on components**, induced by composition in `C`. -/
def π₀comp {a b c : O} : π₀Hom a b → π₀Hom b c → π₀Hom a c :=
  SSet.π₀.lift (fun x => SSet.π₀.lift (fun y => SSet.π₀.mk (lcomp 0 x y))
      fun _ _ e => SSet.π₀.sound (comp_edge_right x e).some)
    fun x x' e => funext fun y => by
      induction y using SSet.π₀.rec with
      | mk y => exact SSet.π₀.sound (comp_edge_left e y).some

lemma π₀comp_mk {a b c : O} (x : (EnrichedCategory.Hom a b : SSet.{v}) _⦋0⦌)
    (y : (EnrichedCategory.Hom b c : SSet.{v}) _⦋0⦌) :
    π₀comp (SSet.π₀.mk x) (SSet.π₀.mk y) = SSet.π₀.mk (lcomp 0 x y) := rfl

/-- **`π₀ C` is groupoidal**: every vertex arrow has a two-sided inverse in the component quotients. -/
def IsGroupoidalπ₀ : Prop :=
  ∀ (a b : O) (f : (EnrichedCategory.Hom a b : SSet.{v}) _⦋0⦌), ∃ g : (EnrichedCategory.Hom b a : SSet.{v}) _⦋0⦌,
    π₀comp (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk (lid 0 a) ∧
      π₀comp (SSet.π₀.mk g) (SSet.π₀.mk f) = SSet.π₀.mk (lid 0 b)

/-! ### The coherent nerve -/

variable (O)

/-- `T[n]`: the endpoint-subset thickening of `Fin (n + 1)` (through `ULift`). -/
abbrev T (n : ℕ) : Type v := SimplicialThickening (ULift.{v} (Fin (n + 1)))

/-- **The coherent nerve** `N_hc C_n = Fun_sSet(T[n], C)`, operators by precomposition with the
thickened ordinal maps. -/
def hcNerve : SSet.{max u v} where
  obj n := EnrichedFunctor SSet.{v} (T n.unop.len) O
  map f := ↾((SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp (E := O) SSet.{v})
  map_id i := by
    ext F
    change EnrichedFunctor.comp SSet (SimplicialThickening.functor OrderHom.id) F = F
    rw [SimplicialThickening.functor_id]
    rfl
  map_comp f g := by
    ext F
    change EnrichedFunctor.comp SSet (SimplicialThickening.functor
      ((f ≫ g).unop.toOrderHom.uliftMap)) F = EnrichedFunctor.comp SSet
        (SimplicialThickening.functor g.unop.toOrderHom.uliftMap)
        (EnrichedFunctor.comp SSet (SimplicialThickening.functor f.unop.toOrderHom.uliftMap) F)
    rw [show (f ≫ g).unop.toOrderHom.uliftMap =
      f.unop.toOrderHom.uliftMap.comp g.unop.toOrderHom.uliftMap from rfl, SimplicialThickening.functor_comp]
    rfl

/-- For a simplicial category in Mathlib's sense, `N_hc` is Mathlib's simplicial nerve. -/
lemma hcNerve_eq (C : Type u) [Category.{v} C] [SimplicialCategory C] : hcNerve C = SimplicialNerve C := rfl

end Binerve

end StableAdams.SectionedFibrationClassification
