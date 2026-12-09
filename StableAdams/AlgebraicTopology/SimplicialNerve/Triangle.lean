module

public import StableAdams.AlgebraicTopology.SimplicialNerve.LowSimplices
public import StableAdams.AlgebraicTopology.SimplicialNerve.OrdinaryNerveMap
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubeFamily
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.EdgeInverse
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory

@[expose] public section

/-!
# Coherent edges, triangles and equivalence edges

For a simplicial category `C` (`C : Type u`, `Category.{u} C`):

* `vt x`, `E f`: the coherent vertex of an object and the coherent edge of an ordinary arrow
  (images under `MappingComplexComponents.nerveToCoherent`);
* `tri_of_comp`: a strict composite gives a triangle `T(E f, E g, E (f ≫ g))`;
* `tri_of_edge`: an edge of `C(x, z)` from the vertex of `h` to the vertex of `f ≫ g` gives an
  actual triangle `T(E f, E g, E h)` (a `2`-simplex built from compatible cube families,
  `StableAdams.SectionedFibrationClassification.CubeNerve.CubeData`);
* `isEquivEdge_E`: two inverse triangles make `E f` an equivalence edge of the quasicategory
  `N_hc C`; `isEquivEdge_of_joined`: for locally Kan `C`, the coherent edge of a vertex is an
  equivalence edge when its composites with a second vertex are joined to the identity vertices
  by edges.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory SimplicialCategory
  CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve

open SimplicialThickening StableAdams.SectionedFibrationClassification.CubeNerve

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-! ### Coherent vertices and edges of ordinary arrows -/

/-- The coherent vertex of an object. -/
abbrev vt (x : C) : (SimplicialNerve C) _⦋0⦌ :=
  (MappingComplexComponents.nerveToCoherent C).app _ (nerveEquiv.symm x)

/-- **The coherent edge of an ordinary arrow.** -/
abbrev E {x y : C} (f : x ⟶ y) : (SimplicialNerve C).Edge (vt x) (vt y) :=
  (nerve.edgeMk f).map (MappingComplexComponents.nerveToCoherent C)

lemma E_id (x : C) : E (𝟙 x) = SSet.Edge.id (vt x) := by
  rw [E, nerve.edgeMk_id]
  exact SSet.Edge.map_id _ _

lemma E_edge {x y : C} (f : x ⟶ y) :
    (E f).edge = (MappingComplexComponents.nerveToCoherent C).app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve C) _⦋1⦌) := rfl

/-- **Strict composites give triangles.** -/
theorem tri_of_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    Nonempty (SSet.Edge.CompStruct (E f) (E g) (E (f ≫ g))) :=
  ⟨(((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some).map _⟩

/-! ### Triangles from hom edges -/

section Cube

/-- `ULift (Fin 3)`. -/
abbrev J3 : Type u := ULift.{u} (Fin 3)

variable (x y z : C)

/-- The three objects. -/
def ob3 : Fin 3 → C
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨_ + 2, _⟩ => z

/-- The map `𝟙 → K` of a vertex. -/
abbrev pt {K : SSet.{u}} (v : K _⦋0⦌) : 𝟙_ SSet.{u} ⟶ K := (SSet.unitHomEquiv K).symm v

/-- Evaluation of a cube on `(a, b) ∋ 1` at the coordinate `1`. -/
def ev1 (a b : J3.{u}) (ha : a < ⟨1⟩) (hb : (⟨1⟩ : J3.{u}) < b) :
    Cube (Int a b) ⟶ (Δ[1] : SSet.{u}) where
  app U := TypeCat.ofHom fun c => cv c ⟨⟨1⟩, ha, hb⟩
  naturality _ _ _ := rfl

lemma ulift_le {a b : J3.{u}} (h : a ≤ b) : a.down.val ≤ b.down.val := h

variable {x y z} (f : x ⟶ y) (g : y ⟶ z) (e : (sHom x z : SSet.{u}) _⦋1⦌)

/-- The cube maps of the triangle. -/
def cf : (a b : J3.{u}) → a ≤ b →
    (Cube (Int a b) ⟶ (sHom (ob3 x y z a.down) (ob3 x y z b.down) : SSet.{u}))
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => toUnit _ ≫ eId SSet.{u} x
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => toUnit _ ≫ pt (homEquiv' x y f)
  | ⟨⟨0, _⟩⟩, ⟨⟨_ + 2, _⟩⟩, _ =>
      ev1 _ _ (show (0 : ℕ) < 1 by omega) (show (1 : ℕ) < _ + 2 by omega) ≫
        SSet.yonedaEquiv.symm e
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h => absurd (ulift_le h) (by simp)
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => toUnit _ ≫ eId SSet.{u} y
  | ⟨⟨1, _⟩⟩, ⟨⟨_ + 2, _⟩⟩, _ => toUnit _ ≫ pt (homEquiv' y z g)
  | ⟨⟨_ + 2, _⟩⟩, ⟨⟨0, _⟩⟩, h => absurd (ulift_le h) (by simp)
  | ⟨⟨_ + 2, _⟩⟩, ⟨⟨1, _⟩⟩, h => absurd (ulift_le h) (by simp)
  | ⟨⟨_ + 2, _⟩⟩, ⟨⟨_ + 2, _⟩⟩, _ => toUnit _ ≫ eId SSet.{u} z

variable (he0 : (sHom x z : SSet.{u}).δ 0 e = homEquiv' x z (f ≫ g))

include he0 in
lemma cf_comp :
    glue (⟨⟨0, by omega⟩⟩ : J3.{u}) ⟨⟨1, by omega⟩⟩ ⟨⟨2, by omega⟩⟩ ≫
        cf f g e ⟨⟨0, by omega⟩⟩ ⟨⟨2, by omega⟩⟩ (show (0 : ℕ) ≤ 2 by omega) =
      (cf f g e ⟨⟨0, by omega⟩⟩ ⟨⟨1, by omega⟩⟩ (show (0 : ℕ) ≤ 1 by omega) ⊗ₘ
        cf f g e ⟨⟨1, by omega⟩⟩ ⟨⟨2, by omega⟩⟩ (show (1 : ℕ) ≤ 2 by omega)) ≫
        eComp SSet.{u} x y z := by
  ext U ⟨p, q⟩
  have hg : SSet.stdSimplex.objEquiv (cst (1 : Fin 2) U : (Δ[1] : SSet.{u}).obj U) =
      SimplexCategory.const U.unop ⦋0⦌ 0 ≫ SimplexCategory.δ 0 := by
    ext t : 3
    rfl
  change (sHom x z : SSet.{u}).map (SSet.stdSimplex.objEquiv
      (cst (1 : Fin 2) U : (Δ[1] : SSet.{u}).obj U)).op e = (eComp SSet.{u} x y z).app U
    ((sHom x y : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (homEquiv' x y f),
      (sHom y z : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (homEquiv' y z g))
  rw [hg, op_comp, Functor.map_comp_apply]
  change (sHom x z : SSet.{u}).map _ ((sHom x z : SSet.{u}).δ 0 e) = _
  rw [he0, ← StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.eComp_natural (C := C) x y z
    (SimplexCategory.const U.unop ⦋0⦌ 0).op (homEquiv' x y f) (homEquiv' y z g),
    ← StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.homEquiv'_comp]

include he0 in
/-- **The compatible cube family of the triangle.** -/
def triData : CubeData J3.{u} C where
  x t := ob3 x y z t.as.down
  f a b h := cf f g e a.as b.as h
  f_id a := by
    obtain ⟨⟨⟨a, ha⟩⟩⟩ := a
    match a, ha with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, _ => rfl
  comp a c b h1 h2 := by
    obtain ⟨⟨⟨a, ha⟩⟩⟩ := a
    obtain ⟨⟨⟨c, hc⟩⟩⟩ := c
    obtain ⟨⟨⟨b, hb⟩⟩⟩ := b
    change a < c at h1
    change c < b at h2
    obtain rfl : a = 0 := by omega
    obtain rfl : c = 1 := by omega
    obtain rfl : b = 2 := by omega
    exact cf_comp f g e he0

/-- **The triangle `2`-simplex.** -/
def triSimplex : (SimplicialNerve C) _⦋2⦌ := ofData J3.{u} C (triData f g e he0)

lemma ofData_map_app {J : Type u} [LinearOrder J] (D : CubeData J C)
    (a b : SimplicialThickening J) (h : a.as ≤ b.as) (U : SimplexCategoryᵒᵖ)
    (v : (sHom a b : SSet.{u}).obj U) :
    ((ofData J C D).map a b).app U v = (D.f a b h).app U ((toCube a.as b.as).app U v) := by
  simp only [ofData]
  rw [dite_eq_left h]
  rfl

/-- The vertex of `T[1](0, 1)`. -/
def p01 : (sHom (t0 : SimplicialThickening (ULift.{u} (Fin 2))) t1 : SSet.{u}) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨Set.univ, trivial, trivial, fun k _ => Fin.zero_le k.down,
    fun k _ => by have := k.down.isLt; change k.down.val ≤ 1; omega⟩ : SimplicialThickening.Path _ _)

lemma nTC_vertex {x' y' : C} (φ : x' ⟶ y') :
    (((MappingComplexComponents.nerveToCoherent C).app (op ⦋1⦌) (ComposableArrows.mk₁ φ : (nerve C) _⦋1⦌)).map
      t0 t1).app _ p01 = homEquiv' x' y' φ := by
  rw [MappingComplexComponents.nerveToCoherent_map _ (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le _)]
  rfl

/-- **The face `d₂` of the triangle is `E f`.** -/
lemma tri_d2 : (SimplicialNerve C).δ 2 (triSimplex f g e he0) = (E f).edge := by
  refine nhc1_ext _ _ ?_ p01 (heq_of_eq ?_)
  · funext i
    obtain ⟨⟨i, hi⟩⟩ := i
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · refine Eq.trans ?_ (nTC_vertex f).symm
    change ((ofData J3.{u} C (triData f g e he0)).map
      ⟨(SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap t0.{u}.as⟩
      ⟨(SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap t1.as⟩).app (op ⦋0⦌)
      (((SimplicialThickening.functor (SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap).map
        t0 t1).app _ p01) = _
    refine (ofData_map_app (triData f g e he0)
      ⟨(SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap t0.{u}.as⟩
      ⟨(SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap t1.{u}.as⟩ (by decide) (op ⦋0⦌) _).trans ?_
    exact (SSet.unitHomEquiv _).apply_symm_apply _

/-- **The face `d₀` of the triangle is `E g`.** -/
lemma tri_d0 : (SimplicialNerve C).δ 0 (triSimplex f g e he0) = (E g).edge := by
  refine nhc1_ext _ _ ?_ p01 (heq_of_eq ?_)
  · funext i
    obtain ⟨⟨i, hi⟩⟩ := i
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · refine Eq.trans ?_ (nTC_vertex g).symm
    change ((ofData J3.{u} C (triData f g e he0)).map
      ⟨(SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap t0.{u}.as⟩
      ⟨(SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap t1.as⟩).app (op ⦋0⦌)
      (((SimplicialThickening.functor (SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap).map
        t0 t1).app _ p01) = _
    refine (ofData_map_app (triData f g e he0)
      ⟨(SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap t0.{u}.as⟩
      ⟨(SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap t1.{u}.as⟩ (by decide) (op ⦋0⦌) _).trans ?_
    exact (SSet.unitHomEquiv _).apply_symm_apply _

lemma one_not_mem_image (S : Set (ULift.{u} (Fin 2))) :
    (⟨1⟩ : ULift.{u} (Fin 3)) ∉ (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap '' S := by
  rintro ⟨⟨k⟩, -, hk⟩
  have h' := congrArg (fun t : ULift.{u} (Fin 3) => t.down.val) hk
  fin_cases k <;> simp_all <;> contradiction

variable (h : x ⟶ z) (he1 : (sHom x z : SSet.{u}).δ 1 e = homEquiv' x z h)

include he1 in
/-- **The face `d₁` of the triangle is `E h`.** -/
lemma tri_d1 : (SimplicialNerve C).δ 1 (triSimplex f g e he0) = (E h).edge := by
  refine nhc1_ext _ _ ?_ p01 (heq_of_eq ?_)
  · funext i
    obtain ⟨⟨i, hi⟩⟩ := i
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · refine Eq.trans ?_ (nTC_vertex h).symm
    change ((ofData J3.{u} C (triData f g e he0)).map
      ⟨(SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap t0.{u}.as⟩
      ⟨(SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap t1.{u}.as⟩).app (op ⦋0⦌)
      (((SimplicialThickening.functor (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap).map
        t0 t1).app _ p01) = _
    refine (ofData_map_app (triData f g e he0)
      ⟨(SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap t0.{u}.as⟩
      ⟨(SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap t1.{u}.as⟩ (by decide) (op ⦋0⦌)
      _).trans ?_
    show (sHom x z : SSet.{u}).map (SSet.stdSimplex.objEquiv _).op e = _
    rw [← he1]
    refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => (sHom x z : SSet.{u}).map φ.op e) ?_
    ext t : 3
    fin_cases t
    refine (toCube_app _ _ _).trans ?_
    exact ite_eq_right (one_not_mem_image _)

include e he0 he1 in
/-- **An edge of `C(x, z)` from `h` to `f ≫ g` gives a triangle `T(E f, E g, E h)`.** -/
theorem tri_of_edge : Nonempty (SSet.Edge.CompStruct (E f) (E g) (E h)) :=
  ⟨SSet.Edge.CompStruct.mk (triSimplex f g e he0) (tri_d2 f g e he0) (tri_d0 f g e he0)
    (tri_d1 f g e he0 h he1)⟩

end Cube

end StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve

namespace StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve

open SSet

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- **Edges of a Kan complex can be reversed.** -/
lemma kan_rev {K : SSet.{u}} [KanComplex K] (e : K _⦋1⦌) :
    ∃ e' : K _⦋1⦌, K.δ 1 e' = K.δ 0 e ∧ K.δ 0 e' = K.δ 1 e := by
  obtain ⟨g, α, β, h2, h0, h1, -, -, -⟩ :=
    StableAdams.SectionedFibrationClassification.kanComplex_edge_inverse (yonedaEquiv.symm e)
  refine ⟨SSet.yonedaEquiv g, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, ← h0, ← h2, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (by decide)).symm
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, ← h0, ← Category.assoc]
    rw [show (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : Δ[0] ⟶ Δ[2]) =
      stdSimplex.δ 0 ≫ stdSimplex.δ 1 from
      (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := (0 : Fin 2))
        (by decide)).symm]
    rw [Category.assoc, h1, ← Category.assoc]
    rw [show (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) : Δ[0] ⟶ Δ[0]) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_self stdSimplex (i := (0 : Fin 1)), Category.id_comp]

/-- Two vertices joined by an edge (from the first to the second). -/
def Joined {K : SSet.{u}} (p q : K _⦋0⦌) : Prop := ∃ e : K _⦋1⦌, K.δ 1 e = p ∧ K.δ 0 e = q

lemma Joined.symm {K : SSet.{u}} [KanComplex K] {p q : K _⦋0⦌} (h : Joined p q) : Joined q p := by
  obtain ⟨e, h1, h0⟩ := h
  obtain ⟨e', h1', h0'⟩ := kan_rev e
  exact ⟨e', h1'.trans h0, h0'.trans h1⟩

lemma Joined.refl {K : SSet.{u}} (p : K _⦋0⦌) : Joined p p :=
  ⟨K.σ 0 p, SSet.δ_comp_σ_succ_apply (i := 0) p,
    SSet.δ_comp_σ_self_apply (i := 0) p⟩

lemma Joined.map {K L : SSet.{u}} (φ : K ⟶ L) {p q : K _⦋0⦌} (h : Joined p q) :
    Joined (φ.app _ p) (φ.app _ q) := by
  obtain ⟨e, h1, h0⟩ := h
  refine ⟨φ.app _ e, ?_, ?_⟩
  · rw [← h1]; exact (ConcreteCategory.congr_hom (φ.naturality _) e).symm
  · rw [← h0]; exact (ConcreteCategory.congr_hom (φ.naturality _) e).symm

/-- The composite of two vertices. -/
abbrev vcomp {a b c : C} (v : (sHom a b : SSet.{u}) _⦋0⦌) (v' : (sHom b c : SSet.{u}) _⦋0⦌) :
    (sHom a c : SSet.{u}) _⦋0⦌ := (eComp SSet.{u} a b c).app (op ⦋0⦌) (v, v')

/-- The identity vertex. -/
abbrev vid (a : C) : (sHom a a : SSet.{u}) _⦋0⦌ := (eId SSet.{u} a).app (op ⦋0⦌) PUnit.unit

/-- **Two inverse triangles make `E f` an equivalence edge.** -/
theorem isEquivEdge_E [(SimplicialNerve C).Quasicategory] {x y : C} (f : x ⟶ y) (g : y ⟶ x)
    (h1 : Nonempty (Edge.CompStruct (E f) (E g) (E (𝟙 x))))
    (h2 : Nonempty (Edge.CompStruct (E g) (E f) (E (𝟙 y)))) :
    StableAdams.SectionedFibrationClassification.QCat.IsEquivEdge (E f) := by
  rw [E_id] at h1 h2
  exact (StableAdams.SectionedFibrationClassification.QCat.isEquivEdge_iff _).2 ⟨E g, h1, h2⟩

/-- **A vertex with a homotopy inverse vertex is an equivalence edge**: if `v ∈ C(a, b)_0` and
`v' ∈ C(b, a)_0` have both composites joined to the identity vertices by edges (either
direction; `C` locally Kan), the coherent edge of `v` is an equivalence edge of `N_hc C`. -/
theorem isEquivEdge_of_joined [(SimplicialNerve C).Quasicategory]
    [hK : ∀ a b : C, KanComplex (sHom a b : SSet.{u})] {a b : C}
    (v : (sHom a b : SSet.{u}) _⦋0⦌) (v' : (sHom b a : SSet.{u}) _⦋0⦌)
    (h1 : Joined (vcomp v v') (vid a)) (h2 : Joined (vcomp v' v) (vid b)) :
    StableAdams.SectionedFibrationClassification.QCat.IsEquivEdge (E ((homEquiv' a b).symm v)) := by
  obtain ⟨e1, e11, e10⟩ := h1.symm
  obtain ⟨e2, e21, e20⟩ := h2.symm
  refine isEquivEdge_E _ ((homEquiv' b a).symm v') ?_ ?_
  · refine tri_of_edge _ _ e1 ?_ _ ?_
    · rw [e10, StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.homEquiv'_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    · rw [e11, StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.homEquiv'_id]
  · refine tri_of_edge _ _ e2 ?_ _ ?_
    · rw [e20, StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.homEquiv'_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    · rw [e21, StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.homEquiv'_id]

end StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve
