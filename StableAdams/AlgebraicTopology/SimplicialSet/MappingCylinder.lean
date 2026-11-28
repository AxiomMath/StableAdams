module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Batteries.Tactic.Lint.Basic
import Batteries.Tactic.Lint.Misc
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.KanQuillen
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The mapping cylinder of a map of simplicial sets

For `p : X ⟶ Y`, the mapping cylinder `Cyl p = X ⊗ Δ[1] ⊔_{X ⊗ {1}} Y` is modelled explicitly:
its `m`-simplices are either pairs `(x, t)` with `t` not the constant vertex `1`, or simplices of
`Y`; an operator making `t` constant `1` sends `(x, t)` to `p x`.

* `cylQ : X ⊗ Δ[1] ⟶ Cyl p`, `cylIn : Y ⟶ Cyl p`, with `ι₁ ≫ cylQ = p ≫ cylIn`, and the
  universal property `cylDesc` for maps out of `Cyl p ⊗ Z`;
* `cylR : Cyl p ⟶ Y`, the retraction, and the deformation `cylD` from the identity to
  `cylR ≫ cylIn`; hence `cylIn` is a weak equivalence;
* `cylSub X' Y'`, the subcylinder over subcomplexes `X' ⊆ X`, `Y' ⊆ Y` with `p(X') ⊆ Y'`, and
  `cylBot`, the copy `X ⊗ {0}`;
* **`anodyne_cylN`**: if `X` and `Y` are contractible and `p : X' ⟶ Y'` is a weak equivalence,
  the inclusion of `cylSub X' Y' ⊔ cylBot` into `Cyl p` is anodyne.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace FatReal

/-! ### Constant edges -/

/-- `t` is the constant vertex `1`. -/
def IsOne {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) : Prop :=
  ∀ a, (stdSimplex.objEquiv t).toOrderHom a = 1

/-- `t` is the constant vertex `0`. -/
def IsZero {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) : Prop :=
  ∀ a, (stdSimplex.objEquiv t).toOrderHom a = 0

lemma IsOne.map {m m' : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj m} (h : IsOne t)
    (φ : m ⟶ m') : IsOne ((Δ[1] : SSet.{u}).map φ t) := fun a => h _

lemma IsZero.map {m m' : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj m} (h : IsZero t)
    (φ : m ⟶ m') : IsZero ((Δ[1] : SSet.{u}).map φ t) := fun a => h _

lemma IsZero.not_isOne {m : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj m} (h : IsZero t) :
    ¬ IsOne t := fun h' => by
  have := (h 0).symm.trans (h' 0)
  exact absurd this (by decide)

lemma isZero_ι₀ {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (x : X.obj m) : IsZero (ι₀.app m x).2 :=
  fun _ => rfl

lemma isOne_ι₁ {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (x : X.obj m) : IsOne (ι₁.app m x).2 :=
  fun _ => rfl

lemma eq_ι₀_of_isZero {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (x : X.obj m)
    {t : (Δ[1] : SSet.{u}).obj m} (h : IsZero t) : (x, t) = ι₀.app m x := by
  refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
  ext a : 3
  exact h a

/-- The pointwise maximum of two edges. -/
def tmax {m : SimplexCategoryᵒᵖ} (t s : (Δ[1] : SSet.{u}).obj m) : (Δ[1] : SSet.{u}).obj m :=
  stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ((stdSimplex.objEquiv t).toOrderHom ⊔ (stdSimplex.objEquiv s).toOrderHom))

lemma tmax_map {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (t s : (Δ[1] : SSet.{u}).obj m) :
    (Δ[1] : SSet.{u}).map φ (tmax t s) = tmax ((Δ[1] : SSet.{u}).map φ t) ((Δ[1] : SSet.{u}).map φ s) :=
  rfl

lemma isOne_tmax_of_right {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m)
    {s : (Δ[1] : SSet.{u}).obj m} (h : IsOne s) : IsOne (tmax t s) := fun a => by
  change (stdSimplex.objEquiv t).toOrderHom a ⊔ (stdSimplex.objEquiv s).toOrderHom a = 1
  rw [h a]
  exact sup_eq_right.2 (Fin.le_last _)

lemma tmax_of_isZero {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m)
    {s : (Δ[1] : SSet.{u}).obj m} (h : IsZero s) : tmax t s = t := by
  apply stdSimplex.objEquiv.injective
  ext a : 3
  change (stdSimplex.objEquiv t).toOrderHom a ⊔ (stdSimplex.objEquiv s).toOrderHom a = _
  rw [h a]
  exact sup_eq_left.2 (Fin.zero_le _)

/-! ### The cylinder -/

variable {X Y : SSet.{u}} (p : X ⟶ Y)

/-- The `m`-simplices of the mapping cylinder. -/
@[nolint unusedArguments]
def CylObj (_p : X ⟶ Y) (m : SimplexCategoryᵒᵖ) : Type u :=
  {z : X.obj m × (Δ[1] : SSet.{u}).obj m // ¬ IsOne z.2} ⊕ Y.obj m

open Classical in
/-- The simplicial operators of the mapping cylinder. -/
def cylMap {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (c : CylObj p m) : CylObj p m' :=
  match c with
  | Sum.inl z =>
    if h : IsOne ((Δ[1] : SSet.{u}).map φ z.1.2) then Sum.inr (Y.map φ (p.app m z.1.1))
    else Sum.inl ⟨(X.map φ z.1.1, (Δ[1] : SSet.{u}).map φ z.1.2), h⟩
  | Sum.inr y => Sum.inr (Y.map φ y)

lemma cylMap_inl_of_isOne {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m')
    (z : {z : X.obj m × (Δ[1] : SSet.{u}).obj m // ¬ IsOne z.2})
    (h : IsOne ((Δ[1] : SSet.{u}).map φ z.1.2)) :
    cylMap p φ (Sum.inl z) = Sum.inr (Y.map φ (p.app m z.1.1)) := dite_eq_left h

lemma cylMap_inl_of_not_isOne {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m')
    (z : {z : X.obj m × (Δ[1] : SSet.{u}).obj m // ¬ IsOne z.2})
    (h : ¬ IsOne ((Δ[1] : SSet.{u}).map φ z.1.2)) :
    cylMap p φ (Sum.inl z) = Sum.inl ⟨(X.map φ z.1.1, (Δ[1] : SSet.{u}).map φ z.1.2), h⟩ := dite_eq_right h

lemma cylMap_inr {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (y : Y.obj m) :
    cylMap p φ (Sum.inr y) = Sum.inr (Y.map φ y) := rfl

lemma cylMap_comp {m m' m'' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (φ' : m' ⟶ m'') (c : CylObj p m) :
    cylMap p (φ ≫ φ') c = cylMap p φ' (cylMap p φ c) := by
  rcases c with z | y
  · by_cases h : IsOne ((Δ[1] : SSet.{u}).map φ z.1.2)
    · rw [cylMap_inl_of_isOne p (φ ≫ φ') z (by rw [Functor.map_comp_apply]; exact h.map φ'),
        cylMap_inl_of_isOne p φ z h, cylMap_inr, Functor.map_comp_apply]
    · rw [cylMap_inl_of_not_isOne p φ z h]
      by_cases h' : IsOne ((Δ[1] : SSet.{u}).map φ' ((Δ[1] : SSet.{u}).map φ z.1.2))
      · rw [cylMap_inl_of_isOne p (φ ≫ φ') z (by rw [Functor.map_comp_apply]; exact h'),
          cylMap_inl_of_isOne p φ' _ h']
        congr 1
        rw [Functor.map_comp_apply, NatTrans.naturality_apply]
      · rw [cylMap_inl_of_not_isOne p (φ ≫ φ') z (by rw [Functor.map_comp_apply]; exact h'),
          cylMap_inl_of_not_isOne p φ' _ h']
        congr 1
        exact Subtype.ext (Prod.ext (Functor.map_comp_apply _ _ _ _)
          (Functor.map_comp_apply _ _ _ _))
  · change Sum.inr _ = Sum.inr _
    rw [Functor.map_comp_apply]

/-- **The mapping cylinder** of `p`. -/
def Cyl : SSet.{u} where
  obj m := CylObj p m
  map φ := TypeCat.ofHom (cylMap p φ)
  map_id m := by
    ext c
    rcases c with z | y
    · change cylMap p (𝟙 m) (Sum.inl z) = Sum.inl z
      have h : ¬ IsOne ((Δ[1] : SSet.{u}).map (𝟙 m) z.1.2) := by
        rw [Functor.map_id_apply]; exact z.2
      rw [cylMap_inl_of_not_isOne p _ z h]
      congr 1
      exact Subtype.ext (Prod.ext (Functor.map_id_apply _ _ _) (Functor.map_id_apply _ _ _))
    · change Sum.inr (Y.map (𝟙 m) y) = Sum.inr y
      rw [Functor.map_id_apply]
  map_comp {m m' m''} φ φ' := by
    ext c
    exact cylMap_comp p φ φ' c

lemma cyl_map_apply {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (c : (Cyl p).obj m) :
    (Cyl p).map φ c = cylMap p φ c := rfl

/-- The inclusion of the base `Y ⟶ Cyl p`. -/
def cylIn : Y ⟶ Cyl p where
  app m := TypeCat.ofHom fun y => (Sum.inr y : CylObj p m)
  naturality _ _ _ := rfl

open Classical in
/-- The quotient map on simplices. -/
def cylQApp {m : SimplexCategoryᵒᵖ} (x : X.obj m) (t : (Δ[1] : SSet.{u}).obj m) : CylObj p m :=
  if h : IsOne t then Sum.inr (p.app m x) else Sum.inl ⟨(x, t), h⟩

lemma cylQApp_of_isOne {m : SimplexCategoryᵒᵖ} (x : X.obj m) {t : (Δ[1] : SSet.{u}).obj m}
    (h : IsOne t) : cylQApp p x t = Sum.inr (p.app m x) := dite_eq_left h

lemma cylQApp_of_not_isOne {m : SimplexCategoryᵒᵖ} (x : X.obj m) {t : (Δ[1] : SSet.{u}).obj m}
    (h : ¬ IsOne t) : cylQApp p x t = Sum.inl ⟨(x, t), h⟩ := dite_eq_right h

lemma cylQApp_map {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (x : X.obj m)
    (t : (Δ[1] : SSet.{u}).obj m) :
    cylQApp p (X.map φ x) ((Δ[1] : SSet.{u}).map φ t) = cylMap p φ (cylQApp p x t) := by
  by_cases h : IsOne t
  · rw [cylQApp_of_isOne p _ (h.map φ), cylQApp_of_isOne p _ h, cylMap_inr,
      NatTrans.naturality_apply]
  · rw [cylQApp_of_not_isOne p _ h]
    by_cases h' : IsOne ((Δ[1] : SSet.{u}).map φ t)
    · rw [cylQApp_of_isOne p _ h', cylMap_inl_of_isOne p φ _ h', NatTrans.naturality_apply]
    · rw [cylQApp_of_not_isOne p _ h', cylMap_inl_of_not_isOne p φ _ h']

/-- The quotient map `X ⊗ Δ[1] ⟶ Cyl p`. -/
def cylQ : X ⊗ Δ[1] ⟶ Cyl p where
  app m := TypeCat.ofHom fun z => cylQApp p z.1 z.2
  naturality m m' φ := by
    ext ⟨x, t⟩
    exact cylQApp_map p φ x t

lemma cylQ_apply {m : SimplexCategoryᵒᵖ} (z : (X ⊗ Δ[1]).obj m) :
    (cylQ p).app m z = cylQApp p z.1 z.2 := rfl

/-- The retraction on simplices. -/
def cylRApp (m : SimplexCategoryᵒᵖ) (c : CylObj p m) : Y.obj m :=
  match c with
  | Sum.inl z => p.app m z.1.1
  | Sum.inr y => y

lemma cylRApp_map {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (c : CylObj p m) :
    cylRApp p m' (cylMap p φ c) = Y.map φ (cylRApp p m c) := by
  rcases c with z | y
  · by_cases h : IsOne ((Δ[1] : SSet.{u}).map φ z.1.2)
    · rw [cylMap_inl_of_isOne p φ z h]
      rfl
    · rw [cylMap_inl_of_not_isOne p φ z h]
      exact NatTrans.naturality_apply p φ z.1.1
  · rfl

/-- The retraction `Cyl p ⟶ Y`. -/
def cylR : Cyl p ⟶ Y where
  app m := TypeCat.ofHom (cylRApp p m)
  naturality m m' φ := by
    ext c
    exact cylRApp_map p φ c

@[reassoc (attr := simp)]
lemma cylIn_cylR : cylIn p ≫ cylR p = 𝟙 Y := rfl

/-! ### The deformation onto the base -/

/-- The deformation on simplices. -/
def cylDApp (m : SimplexCategoryᵒᵖ) (c : CylObj p m) (s : (Δ[1] : SSet.{u}).obj m) :
    CylObj p m :=
  match c with
  | Sum.inl z => cylQApp p z.1.1 (tmax z.1.2 s)
  | Sum.inr y => Sum.inr y

lemma cylDApp_map {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (c : CylObj p m)
    (s : (Δ[1] : SSet.{u}).obj m) :
    cylDApp p m' (cylMap p φ c) ((Δ[1] : SSet.{u}).map φ s) = cylMap p φ (cylDApp p m c s) := by
  rcases c with z | y
  · change _ = cylMap p φ (cylQApp p z.1.1 (tmax z.1.2 s))
    rw [← cylQApp_map, tmax_map]
    by_cases h : IsOne ((Δ[1] : SSet.{u}).map φ z.1.2)
    · rw [cylMap_inl_of_isOne p φ z h, cylQApp_of_isOne p _ ?_]
      · exact congrArg Sum.inr (NatTrans.naturality_apply p φ z.1.1).symm
      · intro a
        change (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ z.1.2)).toOrderHom a ⊔ _ = 1
        rw [h a]
        exact sup_eq_left.2 (Fin.le_last _)
    · rw [cylMap_inl_of_not_isOne p φ z h]
      rfl
  · rfl

/-- **The deformation** `Cyl p ⊗ Δ[1] ⟶ Cyl p` from the identity to `cylR ≫ cylIn`. -/
def cylD : Cyl p ⊗ Δ[1] ⟶ Cyl p where
  app m := TypeCat.ofHom fun x => cylDApp p m x.1 x.2
  naturality m m' φ := by
    ext ⟨c, s⟩
    exact cylDApp_map p φ c s

lemma cylDApp_of_isZero {m : SimplexCategoryᵒᵖ} (c : CylObj p m) {s : (Δ[1] : SSet.{u}).obj m}
    (hs : IsZero s) : cylDApp p m c s = c := by
  rcases c with z | y
  · change cylQApp p z.1.1 (tmax z.1.2 s) = Sum.inl z
    rw [tmax_of_isZero _ hs, cylQApp_of_not_isOne p _ z.2]
  · rfl

lemma cylDApp_of_isOne {m : SimplexCategoryᵒᵖ} (c : CylObj p m) {s : (Δ[1] : SSet.{u}).obj m}
    (hs : IsOne s) : cylDApp p m c s = Sum.inr (cylRApp p m c) := by
  rcases c with z | y
  · change cylQApp p z.1.1 (tmax z.1.2 s) = _
    rw [cylQApp_of_isOne p _ (isOne_tmax_of_right _ hs)]
    rfl
  · rfl

lemma ι₀_cylD : ι₀ ≫ cylD p = 𝟙 _ := by
  ext m c
  exact cylDApp_of_isZero p c (isZero_ι₀ (X := Cyl p) c)

lemma ι₁_cylD : ι₁ ≫ cylD p = cylR p ≫ cylIn p := by
  ext m c
  exact cylDApp_of_isOne p c (isOne_ι₁ (X := Cyl p) c)

/-- **The base inclusion is a weak equivalence.** -/
theorem isWeakEquivalence_cylIn : SSetW.IsWeakEquivalence (cylIn p) :=
  HoLim.isWeakEquivalence_of_homotopic' _ (cylR p) (HoLim.Homotopic.of_eq (cylIn_cylR p))
    (HoLim.Homotopic.of_homotopy (HoLim.mkHomotopy (cylD p) (ι₀_cylD p) (ι₁_cylD p))).symm

/-! ### Subcylinders -/

/-- Membership in the subcylinder over `X' ⊆ X`, `Y' ⊆ Y`. -/
def CylMem (X' : X.Subcomplex) (Y' : Y.Subcomplex) {m : SimplexCategoryᵒᵖ} (c : CylObj p m) :
    Prop :=
  match c with
  | Sum.inl z => z.1.1 ∈ X'.obj m
  | Sum.inr y => y ∈ Y'.obj m

variable (X' : X.Subcomplex) (Y' : Y.Subcomplex) (hXY : X' ≤ Y'.preimage p)

include hXY in
lemma cylMem_map {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') {c : CylObj p m}
    (hc : CylMem p X' Y' c) : CylMem p X' Y' (cylMap p φ c) := by
  rcases c with z | y
  · by_cases h : IsOne ((Δ[1] : SSet.{u}).map φ z.1.2)
    · rw [cylMap_inl_of_isOne p φ z h]
      exact Y'.map φ (hXY _ hc)
    · rw [cylMap_inl_of_not_isOne p φ z h]
      exact X'.map φ hc
  · exact Y'.map φ hc

/-- **The subcylinder** over `X' ⊆ X`, `Y' ⊆ Y`. -/
def cylSub : (Cyl p).Subcomplex where
  obj m := {c | CylMem p X' Y' c}
  map φ _ hc := cylMem_map p X' Y' hXY φ hc

/-- Membership in the bottom copy. -/
def IsBot {m : SimplexCategoryᵒᵖ} (c : CylObj p m) : Prop :=
  match c with
  | Sum.inl z => IsZero z.1.2
  | Sum.inr _ => False

/-- **The bottom copy** `X ⊗ {0}`. -/
def cylBot : (Cyl p).Subcomplex where
  obj m := {c | IsBot p c}
  map {m m'} φ := by
    rintro (z | y) hc
    · change IsBot p (cylMap p φ (Sum.inl z))
      rw [cylMap_inl_of_not_isOne p φ z (IsZero.not_isOne (IsZero.map hc φ))]
      exact IsZero.map hc φ
    · exact hc.elim

/-! ### The anodyne subcylinder -/

/-- The restriction `X' ⟶ Y'` of `p`. -/
def pRes : (X' : SSet.{u}) ⟶ (Y' : SSet.{u}) where
  app m := TypeCat.ofHom fun x => ⟨p.app m x.1, hXY _ x.2⟩
  naturality _ _ φ := by
    ext x
    refine Subtype.ext ?_
    exact NatTrans.naturality_apply p φ x.1

/-- The base inclusion into the subcylinder. -/
def iSub : (Y' : SSet.{u}) ⟶ (cylSub p X' Y' hXY : SSet.{u}) where
  app m := TypeCat.ofHom fun y => ⟨Sum.inr y.1, y.2⟩
  naturality _ _ _ := rfl

include hXY in
lemma cylRApp_mem {m : SimplexCategoryᵒᵖ} {c : CylObj p m} (hc : CylMem p X' Y' c) :
    cylRApp p m c ∈ Y'.obj m := by
  rcases c with z | y
  · exact hXY _ hc
  · exact hc

/-- The retraction of the subcylinder. -/
def rSub : (cylSub p X' Y' hXY : SSet.{u}) ⟶ (Y' : SSet.{u}) where
  app m := TypeCat.ofHom fun c => ⟨cylRApp p m c.1, cylRApp_mem p X' Y' hXY c.2⟩
  naturality _ _ φ := by
    ext c
    refine Subtype.ext ?_
    exact cylRApp_map p φ c.1

include hXY in
lemma cylDApp_mem {m : SimplexCategoryᵒᵖ} {c : CylObj p m} (hc : CylMem p X' Y' c)
    (s : (Δ[1] : SSet.{u}).obj m) : CylMem p X' Y' (cylDApp p m c s) := by
  rcases c with z | y
  · change CylMem p X' Y' (cylQApp p z.1.1 (tmax z.1.2 s))
    by_cases h : IsOne (tmax z.1.2 s)
    · rw [cylQApp_of_isOne p _ h]
      exact hXY _ hc
    · rw [cylQApp_of_not_isOne p _ h]
      exact hc
  · exact hc

/-- The deformation of the subcylinder. -/
def dSub : (cylSub p X' Y' hXY : SSet.{u}) ⊗ Δ[1] ⟶ (cylSub p X' Y' hXY : SSet.{u}) where
  app m := TypeCat.ofHom fun x => ⟨cylDApp p m x.1.1 x.2, cylDApp_mem p X' Y' hXY x.1.2 x.2⟩
  naturality _ _ φ := by
    ext x
    refine Subtype.ext ?_
    exact cylDApp_map p φ x.1.1 x.2

lemma isWeakEquivalence_rSub : SSetW.IsWeakEquivalence (rSub p X' Y' hXY) := by
  refine HoLim.isWeakEquivalence_of_homotopic' _ (iSub p X' Y' hXY)
    (HoLim.Homotopic.of_homotopy (HoLim.mkHomotopy (dSub p X' Y' hXY) ?_ ?_)).symm
    (HoLim.Homotopic.of_eq rfl)
  · ext m c
    exact Subtype.ext (cylDApp_of_isZero p c.1 (isZero_ι₀ (X := (cylSub p X' Y' hXY : SSet.{u})) c))
  · ext m c
    exact Subtype.ext (cylDApp_of_isOne p c.1 (isOne_ι₁ (X := (cylSub p X' Y' hXY : SSet.{u})) c))

lemma cylMap_ι₀ {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (x : X.obj m) (h : ¬ IsOne (ι₀.app m x).2) :
    cylMap p φ (Sum.inl ⟨(x, (ι₀.app m x).2), h⟩) =
      Sum.inl ⟨(X.map φ x, (ι₀.app m' (X.map φ x)).2), (isZero_ι₀ _).not_isOne⟩ := by
  rw [cylMap_inl_of_not_isOne p φ _ ((isZero_ι₀ x).map φ).not_isOne]
  rfl

/-- The bottom inclusion `X' ⟶ cylSub`. -/
def jSub : (X' : SSet.{u}) ⟶ (cylSub p X' Y' hXY : SSet.{u}) where
  app m := TypeCat.ofHom fun x => ⟨Sum.inl ⟨(x.1, (ι₀.app m x.1).2), (isZero_ι₀ _).not_isOne⟩, x.2⟩
  naturality _ _ φ := by
    ext x
    refine Subtype.ext ?_
    exact (cylMap_ι₀ p φ x.1 _).symm

lemma jSub_rSub : jSub p X' Y' hXY ≫ rSub p X' Y' hXY = pRes p X' Y' hXY := rfl

lemma isWeakEquivalence_jSub (hp : SSetW.IsWeakEquivalence (pRes p X' Y' hXY)) :
    SSetW.IsWeakEquivalence (jSub p X' Y' hXY) :=
  SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_rSub p X' Y' hXY)
    (by rw [jSub_rSub]; exact hp)

/-- The bottom inclusion `X ⟶ cylBot`. -/
def jBot : X ⟶ (cylBot p : SSet.{u}) where
  app m := TypeCat.ofHom fun x => ⟨Sum.inl ⟨(x, (ι₀.app m x).2), (isZero_ι₀ _).not_isOne⟩,
    isZero_ι₀ (X := X) x⟩
  naturality _ _ φ := by
    ext x
    refine Subtype.ext ?_
    exact (cylMap_ι₀ p φ x _).symm

lemma bijective_jBot (m : SimplexCategoryᵒᵖ) : Function.Bijective ((jBot p).app m) := by
  constructor
  · intro x y h
    have h1 := congrArg Subtype.val h
    change (Sum.inl _ : CylObj p m) = Sum.inl _ at h1
    exact congrArg (fun z => z.1.1) (Sum.inl.inj h1)
  · rintro ⟨c, hc⟩
    rcases c with z | y
    · refine ⟨z.1.1, Subtype.ext ?_⟩
      change (Sum.inl _ : CylObj p m) = Sum.inl z
      congr 1
      refine Subtype.ext ?_
      change (z.1.1, (ι₀.app m z.1.1).2) = z.1
      exact (eq_ι₀_of_isZero z.1.1 hc).symm
    · exact hc.elim

instance : IsIso (jBot p) := by
  haveI : ∀ m, IsIso ((jBot p).app m) := fun m =>
    (isIso_iff_bijective ((jBot p).app m)).2 (bijective_jBot p m)
  exact NatIso.isIso_of_isIso_app _

/-- The bottom inclusion `X' ⟶ cylSub ⊓ cylBot`. -/
def jMid : (X' : SSet.{u}) ⟶ ((cylSub p X' Y' hXY ⊓ cylBot p : (Cyl p).Subcomplex) : SSet.{u}) where
  app m := TypeCat.ofHom fun x => ⟨Sum.inl ⟨(x.1, (ι₀.app m x.1).2), (isZero_ι₀ _).not_isOne⟩,
    ⟨x.2, isZero_ι₀ (X := X) x.1⟩⟩
  naturality _ _ φ := by
    ext x
    refine Subtype.ext ?_
    exact (cylMap_ι₀ p φ x.1 _).symm

lemma bijective_jMid (m : SimplexCategoryᵒᵖ) : Function.Bijective ((jMid p X' Y' hXY).app m) := by
  constructor
  · intro x y h
    have h1 := congrArg Subtype.val h
    change (Sum.inl _ : CylObj p m) = Sum.inl _ at h1
    exact Subtype.ext (congrArg (fun z => z.1.1) (Sum.inl.inj h1))
  · rintro ⟨c, hc₁, hc₂⟩
    rcases c with z | y
    · refine ⟨⟨z.1.1, hc₁⟩, Subtype.ext ?_⟩
      change (Sum.inl _ : CylObj p m) = Sum.inl z
      congr 1
      refine Subtype.ext ?_
      change (z.1.1, (ι₀.app m z.1.1).2) = z.1
      exact (eq_ι₀_of_isZero z.1.1 hc₂).symm
    · exact hc₂.elim

instance : IsIso (jMid p X' Y' hXY) := by
  have : ∀ m, IsIso ((jMid p X' Y' hXY).app m) := fun m =>
    (isIso_iff_bijective ((jMid p X' Y' hXY).app m)).2 (bijective_jMid p X' Y' hXY m)
  exact NatIso.isIso_of_isIso_app _

open SSet.modelCategoryQuillen KanQuillen in
/-- A monomorphism which is a weak equivalence is anodyne. -/
lemma anodyne_of_mono_weq {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hw : SSetW.IsWeakEquivalence i) : anodyneExtensions i :=
  trivialCofibrations_le_anodyne keyFacts i
    ⟨by have := cofibration_of_mono i; exact HomotopicalAlgebra.mem_cofibrations i, hw⟩

/-- The map to the point. -/
abbrev toPt (Z : SSet.{u}) : Z ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Z

lemma comp_toPt {Z W : SSet.{u}} (f : Z ⟶ W) : f ≫ toPt W = toPt Z :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **The anodyne subcylinder.** If `X` and `Y` are contractible and `p : X' ⟶ Y'` is a weak
equivalence, then `cylSub X' Y' ⊔ cylBot ⊆ Cyl p` is anodyne. -/
theorem anodyne_cylN (hX : SSetW.IsWeakEquivalence (toPt X))
    (hY : SSetW.IsWeakEquivalence (toPt Y)) (hp : SSetW.IsWeakEquivalence (pRes p X' Y' hXY)) :
    anodyneExtensions (cylSub p X' Y' hXY ⊔ cylBot p).ι := by
  have sq : Subcomplex.BicartSq (cylSub p X' Y' hXY ⊓ cylBot p) (cylSub p X' Y' hXY) (cylBot p)
      (cylSub p X' Y' hXY ⊔ cylBot p) := ⟨rfl, rfl⟩
  have w₁₂ : SSetW.IsWeakEquivalence (Subcomplex.homOfLE sq.le₁₂) :=
    SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso (jMid p X' Y' hXY))
      (isWeakEquivalence_jSub p X' Y' hXY hp)
  have a₃₄ : anodyneExtensions (Subcomplex.homOfLE sq.le₃₄) :=
    MorphismProperty.of_isPushout sq.isPushout.flip (anodyne_of_mono_weq _ w₁₂)
  have w₃ : SSetW.IsWeakEquivalence (toPt (cylBot p : SSet.{u})) :=
    SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso (jBot p))
      (by rw [comp_toPt]; exact hX)
  have w₄ : SSetW.IsWeakEquivalence (toPt ((cylSub p X' Y' hXY ⊔ cylBot p : (Cyl p).Subcomplex) : SSet.{u})) :=
    SSetW.IsWeakEquivalence.of_comp_right
      (KanQuillen.anodyneExtensions_le_weakEquivalences _ a₃₄) (by rw [comp_toPt]; exact w₃)
  have wC : SSetW.IsWeakEquivalence (toPt (Cyl p)) :=
    SSetW.IsWeakEquivalence.of_comp_right (isWeakEquivalence_cylIn p) (by rw [comp_toPt]; exact hY)
  exact anodyne_of_mono_weq _ (SSetW.IsWeakEquivalence.of_comp_left wC (by rw [comp_toPt]; exact w₄))

end FatReal

end StableAdams.EtaleHomotopyType
