module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.CubeQuotient
public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.CubicalHornPieces
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller

@[expose] public section

/-!
# Coherent right mapping spaces are the pinched right-Hom objects

For a simplicial category `C` and objects `x, y`, put `K = C(x, y)`. An `n`-simplex of
`Map^R_{N_hc C}(x, y)` is a coherent `(n + 1)`-simplex with vertices `x, …, x, y` and constant initial
face. Its intervals between initial vertices are identities, so its cube data is determined by the top
cube map `(Δ[1])ⁿ → K`; on a positive face `t_j = 1` this map is the interval starting at `j`, so it
forgets the earlier coordinates and descends to the positive pinched cube `Sⁿ₊`. Conversely every map
`Sⁿ₊ → K` defines compatible cube data. Ordinal operators act on the top cube by direct images, which
on normal flags is the direct image of flags. Hence `Map^R_{N_hc C}(x, y) ≅ R_{S₊} K`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentMapRes

universe v u

open SSet CubeNerve Binerve Pinched MappingSpace CoherentHorn

/-! ### The positive pinched cube in an arbitrary universe -/

/-- The labels `[n]`, in universe `v`. -/
abbrev Lb (n : ℕ) : Type v := ULift.{v} (Fin (n + 1))

/-- The coordinate labelling `i ↦ i + 1`. -/
abbrev lab {n : ℕ} (i : Fin n) : Lb.{v} n := ULift.up i.succ

lemma lab_ne_bot {n : ℕ} (i : Fin n) : lab.{v} i ≠ ⊥ := fun e => Fin.succ_ne_zero i (congrArg ULift.down e)

lemma lab_injective (n : ℕ) : Function.Injective (lab.{v} (n := n)) := fun _ _ e =>
  Fin.succ_injective _ (congrArg ULift.down e)

lemma lab_surj {n : ℕ} (a : Lb.{v} n) (ha : a ≠ ⊥) : ∃ i, lab i = a := by
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (fun e : a.down = 0 => ha (ULift.ext e))
  exact ⟨i, ULift.ext hi⟩

lemma lab_le_lab {n : ℕ} (i j : Fin n) : lab.{v} i ≤ lab j ↔ i ≤ j := Fin.succ_le_succ_iff

lemma relPlus_iff_lab {n : ℕ} {U : SimplexCategoryᵒᵖ} (x y : (cube.{v} n).obj U) :
    RelPlus n x y ↔ Rel (lab.{v} (n := n)) x y := by
  unfold RelPlus Rel
  simp only [lab_le_lab]

/-- `Sⁿ₊` as normal flags, in universe `v`. -/
abbrev SpU (n : ℕ) : SSet.{v} := flagSSet (Lb.{v} n)

/-- The normal form `Qⁿ → Sⁿ₊`. -/
noncomputable abbrev nfU (n : ℕ) : cube.{v} n ⟶ SpU.{v} n := nfHom (lab.{v} (n := n))

/-- **The normal form identification** `Sⁿ₊ (quotient) → Sⁿ₊ (flags)`. -/
noncomputable def nfPlusU (n : ℕ) : cubePlus.{v} n ⟶ SpU.{v} n :=
  quotDesc _ _ _ (nfU n) fun h => nf_eq_of_rel _ lab_ne_bot ((relPlus_iff_lab _ _).1 h)

instance isIso_nfPlusU (n : ℕ) : IsIso (nfPlusU.{v} n) :=
  isIso_quotDesc _ lab_ne_bot lab_surj (lab_injective n) _ _ fun x y => relPlus_iff_lab x y

/-- The quotient map `Qⁿ → Sⁿ₊`. -/
noncomputable def qπ (n : ℕ) : cube.{v} n ⟶ cubePlus.{v} n := quotπ _ _ _

/-- Maps out of `Sⁿ₊`. -/
noncomputable def qD (n : ℕ) {Y : SSet.{v}} (f : cube.{v} n ⟶ Y)
    (hf : ∀ {U : SimplexCategoryᵒᵖ} {z z' : (cube.{v} n).obj U}, RelPlus n z z' → f.app U z = f.app U z') :
    cubePlus.{v} n ⟶ Y :=
  quotDesc _ _ _ f hf

lemma qπ_qD (n : ℕ) {Y : SSet.{v}} (f : cube.{v} n ⟶ Y) (hf) : qπ n ≫ qD n f hf = f := rfl

lemma qD_ext (n : ℕ) {Y : SSet.{v}} {g g' : cubePlus.{v} n ⟶ Y} (h : qπ n ≫ g = qπ n ≫ g') : g = g' :=
  quot_hom_ext _ _ _ h

lemma qπ_nfPlusU (n : ℕ) : qπ n ≫ nfPlusU.{v} n = nfU n := rfl

lemma nfU_inv (n : ℕ) : nfU.{v} n ≫ inv (nfPlusU.{v} n) = qπ n := by
  rw [IsIso.comp_inv_eq, qπ_nfPlusU]

/-! ### `R_{S₊}` -/

lemma flagMap_ulift_id (k : ℕ) : flagMap (𝟙 ⦋k⦌ : ⦋k⦌ ⟶ ⦋k⦌).toOrderHom.uliftMap = 𝟙 (SpU.{v} k) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun F => Flag.image_id F)

lemma flagMap_ulift_comp {k l m : ℕ} (α : ⦋k⦌ ⟶ ⦋l⦌) (β : ⦋l⦌ ⟶ ⦋m⦌) :
    flagMap (α ≫ β).toOrderHom.uliftMap =
      (flagMap α.toOrderHom.uliftMap ≫ flagMap β.toOrderHom.uliftMap : SpU.{v} k ⟶ SpU.{v} m) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun F =>
    (Flag.image_comp α.toOrderHom.uliftMap β.toOrderHom.uliftMap F).symm)

/-- **`R_{S₊} K`**: the `n`-simplices are the maps `Sⁿ₊ → K`; operators precompose with direct images
of normal flags. -/
def RS (K : SSet.{v}) : SSet.{max u v} where
  obj U := ULift.{u} (SpU.{v} U.unop.len ⟶ K)
  map θ := ↾fun g => ULift.up (flagMap θ.unop.toOrderHom.uliftMap ≫ g.down)
  map_id U := by
    ext g : 3
    apply ULift.ext
    change flagMap (𝟙 ⦋U.unop.len⦌ : ⦋U.unop.len⦌ ⟶ ⦋U.unop.len⦌).toOrderHom.uliftMap ≫ g.down = g.down
    rw [flagMap_ulift_id, Category.id_comp]
  map_comp θ θ' := by
    ext g : 3
    apply ULift.ext
    change flagMap (θ'.unop ≫ θ.unop).toOrderHom.uliftMap ≫ g.down =
      flagMap θ'.unop.toOrderHom.uliftMap ≫ flagMap θ.unop.toOrderHom.uliftMap ≫ g.down
    rw [flagMap_ulift_comp, Category.assoc]

/-! ### Reindexing cubes -/

section Reindex

variable {n : ℕ}

/-- Positions `[n + 1]` in universe `v`. -/
abbrev Ps (n : ℕ) : Type v := ULift.{v} (Fin (n + 2))

/-- The initial position. -/
abbrev p0 : Ps.{v} n := ULift.up 0

/-- The final position. -/
abbrev pL : Ps.{v} n := ULift.up (Fin.last (n + 1))

/-- The position `i + 1` of the coordinate `i`. -/
abbrev pos (i : Fin n) : Ps.{v} n := ULift.up i.succ.castSucc

lemma p0_lt_pos (i : Fin n) : p0.{v} < pos.{v} i := by
  change (0 : Fin (n + 2)) < i.succ.castSucc
  rw [Fin.lt_def]; simp

lemma pos_lt_pL (i : Fin n) : pos.{v} i < pL.{v} := by
  change i.succ.castSucc < Fin.last (n + 1)
  exact Fin.castSucc_lt_last _

/-- The coordinate of an interior position. -/
def idx (w : CubeNerve.Int (p0.{v} (n := n)) pL) : Fin n :=
  ⟨w.1.down.val - 1, by
    have h1 : (0 : Fin (n + 2)) < w.1.down := w.2.1
    have h2 : w.1.down < Fin.last (n + 1) := w.2.2
    rw [Fin.lt_def] at h1 h2
    simp at h1 h2
    omega⟩

lemma pos_idx (w : CubeNerve.Int (p0.{v} (n := n)) pL) : pos (idx w) = w.1 := by
  have h1 : (0 : Fin (n + 2)) < w.1.down := w.2.1
  rw [Fin.lt_def] at h1
  apply ULift.ext
  apply Fin.ext
  simp [idx]
  omega

lemma idx_pos (i : Fin n) : idx (⟨pos.{v} i, p0_lt_pos.{v} i, pos_lt_pL.{v} i⟩ : CubeNerve.Int (p0.{v} (n := n)) pL) = i :=
  Fin.ext (by simp [idx])

/-- **The cube of coordinates `1, …, n`** as the interval cube of `(0, n + 1)`. -/
def eCube : cube.{v} n ⟶ Cube (CubeNerve.Int (p0.{v} (n := n)) pL) where
  app U := ↾fun z => mkC fun w => z (idx w)
  naturality _ _ _ := rfl

lemma eCube_val {U : SimplexCategoryᵒᵖ} (z : (cube.{v} n).obj U) (w : CubeNerve.Int (p0.{v} (n := n)) pL) :
    cv ((eCube.{v}).app U z) w = z (idx w) := rfl

lemma pos_lt_of {b : Ps.{v} n} (hb : b.down = Fin.last (n + 1)) (i : Fin n) : pos.{v} i < b := by
  rw [show b = pL from ULift.ext hb]; exact pos_lt_pL.{v} i

/-- **Padding an interval cube** `(a, n + 1)`: coordinates below `a` are zero, the coordinate `a` is
one. -/
def pad (a b : Ps.{v} n) (hb : b.down = Fin.last (n + 1)) : Cube (CubeNerve.Int a b) ⟶ cube.{v} n where
  app U := ↾fun X i => if h : a < pos i then cv X ⟨pos i, h, pos_lt_of hb i⟩ else if pos i = a then CubeNerve.cst 1 U
    else CubeNerve.cst 0 U
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun X => funext fun i => by
    change (if h : a < pos i then _ else if pos i = a then CubeNerve.cst 1 V else CubeNerve.cst 0 V) =
      (Δ[1] : SSet.{v}).map θ (if h : a < pos i then _ else if pos i = a then CubeNerve.cst 1 U else CubeNerve.cst 0 U)
    split_ifs <;> rfl

lemma pad_val (a b : Ps.{v} n) (hb : b.down = Fin.last (n + 1)) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a b)).obj U)
    (i : Fin n) : (pad a b hb).app U X i = if h : a < pos i then cv X ⟨pos i, h, pos_lt_of hb i⟩ else if pos i = a then
      CubeNerve.cst 1 U else CubeNerve.cst 0 U := rfl

lemma pad_eCube_zero : pad.{v} (n := n) p0 pL rfl ≫ eCube = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => funext fun w => ?_)
  change (pad.{v} p0 pL rfl).app U X (idx w) = cv X w
  rw [pad_val, dite_eq_left (by rw [pos_idx]; exact w.2.1)]
  congr 1
  exact Subtype.ext (pos_idx w)

lemma eCube_pad_zero : eCube ≫ pad.{v} (n := n) p0 pL rfl = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => funext fun i => ?_)
  change (pad.{v} p0 pL rfl).app U ((eCube.{v}).app U z) i = z i
  rw [pad_val, dite_eq_left (p0_lt_pos.{v} i), eCube_val, idx_pos]

end Reindex

/-! ### Generic composition lemmas -/

section EqToHom

variable {C : Type*} [Category C]

lemma comp_eqToHom_self {X Y : C} (f : X ⟶ Y) (p : Y = Y) : f ≫ eqToHom p = f := by simp

lemma comp3_eqToHom3 {A B C' D E F : C} (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D) (p : D = E) (q : E = F) (r : F = D) :
    ((f ≫ g ≫ h ≫ eqToHom p) ≫ eqToHom q) ≫ eqToHom r = f ≫ g ≫ h := by
  subst p q; simp

lemma reassoc_eqToHom {A B C' D E F : C} (f : A ⟶ B) (g : B ⟶ C') (p : C' = D) (q : D = F) (r : C' = E) (s : E = F) :
    ((f ≫ g) ≫ eqToHom p) ≫ eqToHom q = f ≫ (g ≫ eqToHom r) ≫ eqToHom s := by
  subst p q r; simp

lemma eq_comp_eqToHom_of {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (p : Y = Z) (h : f ≫ eqToHom p = g) :
    f = g ≫ eqToHom p.symm := by
  subst p; simpa using h

end EqToHom

section Generic

variable {O : Type u} [EnrichedCategory SSet.{v} O]

lemma unit_tensor_comp {X Y : SSet.{v}} {p q r : O} (hpq : p = q)
    (g : Y ⟶ EnrichedCategory.Hom (V := SSet.{v}) q r) :
    ((toUnit X ≫ eId SSet.{v} p ≫ eqToHom (by rw [hpq])) ⊗ₘ g) ≫ eComp SSet.{v} p q r =
      snd X Y ≫ g ≫ eqToHom (by rw [hpq]) := by
  subst hpq
  simp only [eqToHom_refl, Category.comp_id]
  rw [show ((toUnit X ≫ eId SSet.{v} p) ⊗ₘ g) = (toUnit X ⊗ₘ g) ≫ (eId SSet.{v} p ⊗ₘ 𝟙 _) by
    rw [tensorHom_comp_tensorHom, Category.comp_id], toUnit_tensor, tensorHom_id]
  simp only [Category.assoc, e_id_comp, Category.comp_id]

lemma comp_toUnit_assoc' {A B Z : SSet.{v}} (f : A ⟶ B) (X : 𝟙_ SSet.{v} ⟶ Z) : f ≫ toUnit B ≫ X = toUnit A ≫ X := by
  rw [← Category.assoc, toUnit_unique (f ≫ toUnit B) (toUnit A)]

lemma idl_congr {X : SSet.{v}} {p p' a b : O} (hp : p = p')
    (h : EnrichedCategory.Hom (V := SSet.{v}) p p = EnrichedCategory.Hom (V := SSet.{v}) a b)
    (h' : EnrichedCategory.Hom (V := SSet.{v}) p' p' = EnrichedCategory.Hom (V := SSet.{v}) a b) :
    toUnit X ≫ eId SSet.{v} p ≫ eqToHom h = toUnit X ≫ eId SSet.{v} p' ≫ eqToHom h' := by
  subst hp; rfl

lemma idl_congr' {X A B C : SSet.{v}} {p p' : O} (hp : p = p')
    (h1 : EnrichedCategory.Hom (V := SSet.{v}) p p = A) (h2 : A = C)
    (h1' : EnrichedCategory.Hom (V := SSet.{v}) p' p' = B) (h2' : B = C) :
    (toUnit X ≫ eId SSet.{v} p ≫ eqToHom h1) ≫ eqToHom h2 = (toUnit X ≫ eId SSet.{v} p' ≫ eqToHom h1') ≫ eqToHom h2' := by
  subst hp h1 h2 h1'
  simp

/-- An enriched functor with the objects transported along `e`. -/
def tr {A : Type*} [EnrichedCategory SSet.{v} A] (G : EnrichedFunctor SSet.{v} A O) (y : A → O)
    (e : ∀ i, G.obj i = y i) : EnrichedFunctor SSet.{v} A O where
  obj := y
  map i j := tmap G y e i j
  map_id i := tmap_id G y e i
  map_comp i j k := tmap_comp G y e i j k

lemma tr_eq {A : Type*} [EnrichedCategory SSet.{v} A] (G : EnrichedFunctor SSet.{v} A O) (y : A → O)
    (e : ∀ i, G.obj i = y i) : tr G y e = G :=
  eq_of_tmap y (fun _ => rfl) e fun i j => by
    change tmap G y e i j ≫ eqToHom _ = tmap G y e i j
    simp

variable {J : Type v} [LinearOrder J]

/-- **Coherent simplices with prescribed objects are determined by their cube maps.** -/
lemma eq_of_toData {G G' : EnrichedFunctor SSet.{v} (SimplicialThickening J) O} (y : SimplicialThickening J → O)
    (e : ∀ i, G.obj i = y i) (e' : ∀ i, G'.obj i = y i)
    (h : ∀ a b (hab : a.as ≤ b.as),
      (toData J O G).f a b hab ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (e a) (e b)) =
      (toData J O G').f a b hab ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (e' a) (e' b))) :
    G = G' := by
  refine eq_of_tmap y e e' fun a b => ?_
  by_cases hab : a.as ≤ b.as
  · rw [← cancel_epi (cubeIso hab).inv]
    have := h a b hab
    rw [toData_f, toData_f] at this
    exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _))
  · exact hom_ext_of_empty (nerve_path_empty hab) _ _

end Generic

/-! ### Order facts on positions -/

section Positions

variable {n : ℕ}

lemma pos_lt_pos_iff (i j : Fin n) : pos.{v} i < pos j ↔ i < j := by
  change i.succ.castSucc < j.succ.castSucc ↔ i < j
  rw [Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff]

lemma pos_le_pos_iff (i j : Fin n) : pos.{v} i ≤ pos j ↔ i ≤ j := by
  change i.succ.castSucc ≤ j.succ.castSucc ↔ i ≤ j
  rw [Fin.castSucc_le_castSucc_iff, Fin.succ_le_succ_iff]

lemma exists_pos (c : Ps.{v} n) (h0 : c.down ≠ 0) (hL : c.down ≠ Fin.last (n + 1)) : ∃ j : Fin n, pos j = c := by
  obtain ⟨c', hc'⟩ := Fin.exists_castSucc_eq.2 hL
  have : c' ≠ 0 := by rintro rfl; exact h0 hc'.symm
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
  exact ⟨j, ULift.ext hc'⟩

lemma zero_ne_last' : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  rw [ne_eq, Fin.ext_iff]; simp

lemma pos_ne_last (i : Fin n) : (pos.{v} i).down ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne

lemma pos_ne_last' (i : Fin (n + 1)) : (⟨ULift.up.{v} i.castSucc⟩ : T.{v} (n + 1)).as.down ≠ Fin.last (n + 1) :=
  (Fin.castSucc_lt_last _).ne

lemma isOne_eq_cst {U : SimplexCategoryᵒᵖ} {a : (Δ[1] : SSet.{v}).obj U} (h : IsOne a) : a = CubeNerve.cst 1 U := by
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact h k

lemma isOne_cst (U : SimplexCategoryᵒᵖ) : IsOne (CubeNerve.cst.{v} 1 U) := fun _ => rfl

lemma glue_at (a c b : Ps.{v} n) {U : SimplexCategoryᵒᵖ} (L : (Cube (CubeNerve.Int a c)).obj U)
    (R : (Cube (CubeNerve.Int c b)).obj U) (w : CubeNerve.Int a b) :
    cv ((glue a c b).app U ((L, R) : (Cube (CubeNerve.Int a c) ⊗ Cube (CubeNerve.Int c b) : SSet.{v}).obj U)) w =
      if h : w.1 < c then cv L ⟨w.1, w.2.1, h⟩ else if h' : c < w.1 then cv R ⟨w.1, h', w.2.2⟩ else CubeNerve.cst 1 U :=
  rfl

/-- **On the positive face `t_c = 1`, padding forgets the coordinates below `c`.** -/
lemma glue_pad_nf (a c b : Ps.{v} n) (h₁ : a < c) (h₂ : c < b) (hb : b.down = Fin.last (n + 1)) :
    glue a c b ≫ pad a b hb ≫ nfU n = snd _ _ ≫ pad c b hb ≫ nfU n := by
  have hc0 : c.down ≠ 0 := fun e => by
    have : a.down < c.down := h₁
    rw [e] at this; exact absurd this (Fin.not_lt_zero _)
  have hcL : c.down ≠ Fin.last (n + 1) := fun e => by
    have : c.down < b.down := h₂
    rw [e, hb] at this; exact lt_irrefl _ this
  obtain ⟨j, rfl⟩ := exists_pos c hc0 hcL
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun LR => ?_)
  obtain ⟨L, R⟩ := LR
  change nf lab ((pad a b hb).app U ((glue a (pos j) b).app U ((L, R) : (Cube _ ⊗ Cube _ : SSet.{v}).obj U))) =
    nf lab ((pad (pos j) b hb).app U R)
  apply nf_eq_of_rel _ lab_ne_bot
  refine ⟨j, ?_, ?_, fun i hi => ?_⟩
  · rw [pad_val, dite_eq_left h₁, glue_at, dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]
    exact isOne_cst U
  · rw [pad_val, dite_eq_right (lt_irrefl _), ite_eq_left rfl]
    exact isOne_cst U
  · rw [lab_le_lab, ← pos_le_pos_iff.{v}] at hi
    rw [pad_val, pad_val, dite_eq_left (lt_of_lt_of_le h₁ hi), glue_at, dite_eq_right (not_lt.2 hi)]
    rcases hi.lt_or_eq with hi | hi
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right (not_lt.2 hi.ge), dite_eq_right (not_lt.2 hi.ge), ite_eq_left hi.symm]

end Positions

/-! ### Normal forms and direct images -/

section Images

variable {α β : Type v} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β] {m n : ℕ}
  (c : Fin m → α) (c' : Fin n → β)

/-- **Normal forms of direct images**: if the one-sets of `Y` are, up to the bottom, the direct
images of those of `z`, then the normal form of `Y` is the direct image of the normal form of `z`. -/
lemma nf_eq_image (f : α →o β) {U : SimplexCategoryᵒᵖ} (z : (cube.{v} m).obj U) (Y : (cube.{v} n).obj U)
    (hS' : ∀ t a, (a = ⊥ ∨ a ∈ Aset c' Y t) ↔ (a = ⊥ ∨ ∃ s, (s = ⊥ ∨ s ∈ Aset c z t) ∧ f s = a)) :
    nf c' Y = (nf c z).image f := by
  have hS : ∀ t, insert ⊥ (Aset c' Y t) = insert ⊥ ((insert ⊥ (Aset c z t)).image f) := fun t => by
    ext a
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
    simpa only [Finset.mem_insert] using hS' t a
  have hr : rnf c' Y = f (rnf c z) := by
    unfold rnf
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun a ha => ?_
      rw [hS 0] at ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact bot_le
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
        exact f.monotone (Finset.le_max' _ _ hs)
    · refine Finset.le_max' _ _ ?_
      rw [hS 0]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.max'_mem _ _))
  have hr0 : ∀ t, rnf c z ∈ insert ⊥ (Aset c z t) := fun t =>
    Aset_mono c z (Fin.zero_le t) (Finset.max'_mem _ _)
  apply Flag.ext'
  funext t
  ext a
  rw [mem_nf, Flag.image_B, Finset.mem_image, hS t, hr]
  constructor
  · rintro ⟨ha, hle⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact ⟨rnf c z, (mem_nf c z t _).2 ⟨hr0 t, le_rfl⟩, le_antisymm hle bot_le⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
      rcases le_or_gt (rnf c z) s with h | h
      · exact ⟨s, (mem_nf c z t _).2 ⟨hs, h⟩, rfl⟩
      · exact ⟨rnf c z, (mem_nf c z t _).2 ⟨hr0 t, le_rfl⟩, le_antisymm hle (f.monotone h.le)⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs, hle⟩ := (mem_nf c z t _).1 hs
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs), f.monotone hle⟩

end Images

/-! ### Simplices of the right mapping space -/

section Coherent

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- The object of a vertex of `N_hc C`. -/
abbrev vo (z : (hcNerve.{v, u} O) _⦋0⦌) : O := z.obj ⟨ULift.up 0⟩

/-- `K = C(x, y)`. -/
abbrev KH (x y : (hcNerve.{v, u} O) _⦋0⦌) : SSet.{v} := EnrichedCategory.Hom (V := SSet.{v}) (vo x) (vo y)

/-- The objects `x, …, x, y`. -/
def ob (x y : (hcNerve.{v, u} O) _⦋0⦌) (n : ℕ) (t : T.{v} (n + 1)) : O :=
  if t.as.down = Fin.last (n + 1) then vo y else vo x

variable {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}

lemma ob_last (t : T.{v} (n + 1)) (h : t.as.down = Fin.last (n + 1)) : ob x y n t = vo y := ite_eq_left h

lemma ob_ne (t : T.{v} (n + 1)) (h : t.as.down ≠ Fin.last (n + 1)) : ob x y n t = vo x := ite_eq_right h

lemma ne_last_of_le {a b : T.{v} (n + 1)} (h : a.as ≤ b.as) (hb : b.as.down ≠ Fin.last (n + 1)) :
    a.as.down ≠ Fin.last (n + 1) := fun e => hb (le_antisymm (Fin.le_last _) (e ▸ (h : a.as.down ≤ b.as.down)))

lemma ob_same {a b : T.{v} (n + 1)} (h : a.as ≤ b.as)
    (hb : ¬ (b.as.down = Fin.last (n + 1) ∧ a.as.down ≠ Fin.last (n + 1))) : ob x y n a = ob x y n b := by
  by_cases hb' : b.as.down = Fin.last (n + 1)
  · have ha : a.as.down = Fin.last (n + 1) := by
      by_contra ha; exact hb ⟨hb', ha⟩
    rw [ob_last a ha, ob_last b hb']
  · rw [ob_ne a (ne_last_of_le h hb'), ob_ne b hb']

lemma obj_eq (σ : (RMap x y).obj (op ⦋n⦌)) (t : T.{v} (n + 1)) : σ.1.obj t = ob x y n t := by
  obtain ⟨⟨i⟩⟩ := t
  by_cases h : i = Fin.last (n + 1)
  · subst h
    rw [ob_last _ rfl]
    exact congrArg (fun G : EnrichedFunctor SSet.{v} (T.{v} 0) O => G.obj ⟨ULift.up 0⟩) σ.2.2
  · rw [ob_ne _ h]
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 h
    have := congrArg (fun G : EnrichedFunctor SSet.{v} (T.{v} n) O => G.obj ⟨ULift.up i'⟩) σ.2.1
    refine Eq.trans ?_ this
    have e : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i' = i'.castSucc := congrFun Fin.succAbove_last i'
    change σ.1.obj _ = σ.1.obj ⟨ULift.up ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i')⟩
    rw [e]

/-- The simplex with its objects transported to `x, …, x, y`. -/
def TS (σ : (RMap x y).obj (op ⦋n⦌)) : EnrichedFunctor SSet.{v} (T.{v} (n + 1)) O :=
  tr σ.1 (ob x y n) (obj_eq σ)

lemma TS_eq (σ : (RMap x y).obj (op ⦋n⦌)) : TS σ = σ.1 := tr_eq _ _ _

lemma toData_tr {J : Type v} [LinearOrder J] (G : EnrichedFunctor SSet.{v} (SimplicialThickening J) O)
    (y' : SimplicialThickening J → O) (e : ∀ i, G.obj i = y' i) (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    (toData J O (tr G y' e)).f a b h =
      (toData J O G).f a b h ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (e a) (e b)) := by
  change (cubeIso h).inv ≫ G.map a b ≫ eqToHom _ = ((cubeIso h).inv ≫ G.map a b) ≫ eqToHom _
  rw [Category.assoc]

/-- **The cube maps of a constant simplex are identities.** -/
lemma toData_cst {m : ℕ} (G : EnrichedFunctor SSet.{v} (T.{v} m) O)
    (hG : G = (hcNerve.{v, u} O).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op x) (a b : T.{v} m) (h : a.as ≤ b.as)
    (hab : G.obj a = G.obj b) :
    (toData _ O G).f a b h = toUnit _ ≫ eId SSet.{v} (G.obj a) ≫
      eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (G.obj a) q) hab) := by
  subst hG
  exact (toData_comp (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).toOrderHom.uliftMap x a b h).trans
    (toData_collapsed (toData _ O x) _ _ rfl _ _)

/-- `[n] → [n + 1]`, the initial face, on positions. -/
abbrev iniU (n : ℕ) : ULift.{v} (Fin (n + 1)) →o ULift.{v} (Fin (n + 2)) := (ini n).toOrderHom.uliftMap

lemma iniU_apply (i : Fin (n + 1)) : iniU.{v} n (ULift.up i) = ULift.up i.castSucc := ULift.ext (congrFun Fin.succAbove_last i)

lemma iniU_injective : Function.Injective (iniU.{v} n) := fun i j e => by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  rw [iniU_apply, iniU_apply] at e
  exact ULift.ext (Fin.castSucc_injective _ (congrArg ULift.down e))

/-- **Intervals between initial vertices are identities.** -/
lemma fS_init (σ : (RMap x y).obj (op ⦋n⦌)) (a b : T.{v} (n + 1)) (h : a.as ≤ b.as)
    (hb : b.as.down ≠ Fin.last (n + 1)) :
    (toData _ O (TS σ)).f a b h = toUnit _ ≫ eId SSet.{v} (ob x y n a) ≫
      eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (ob x y n a) q)
        ((ob_ne a (ne_last_of_le h hb)).trans (ob_ne b hb).symm)) := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 hb
  obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (ne_last_of_le (b := ⟨ULift.up b'.castSucc⟩) h hb)
  have hab' : (⟨ULift.up a'⟩ : T.{v} n).as ≤ (⟨ULift.up b'⟩ : T.{v} n).as :=
    (Fin.castSucc_le_castSucc_iff.1 (h : a'.castSucc ≤ b'.castSucc) : a' ≤ b')
  have hG : (SimplicialThickening.functor (iniU.{v} n)).comp SSet.{v} (TS σ) =
      (hcNerve.{v, u} O).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x := by
    rw [TS_eq]; exact σ.2.1
  have key := toData_comp (iniU.{v} n) (TS σ) ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab'
  have hne : ∀ i : Fin (n + 1), (⟨iniU.{v} n (ULift.up i)⟩ : T.{v} (n + 1)).as.down ≠ Fin.last (n + 1) := fun i => by
    rw [iniU_apply]; exact pos_ne_last'.{v} i
  have hobj : ((SimplicialThickening.functor (iniU.{v} n)).comp SSet.{v} (TS σ)).obj ⟨ULift.up a'⟩ =
      ((SimplicialThickening.functor (iniU.{v} n)).comp SSet.{v} (TS σ)).obj ⟨ULift.up b'⟩ :=
    (ob_ne _ (hne a')).trans (ob_ne _ (hne b')).symm
  rw [toData_cst _ hG _ _ hab' hobj] at key
  have hfull : ∀ w : CubeNerve.Int (iniU.{v} n (ULift.up a')) (iniU.{v} n (ULift.up b')),
      ∃ s : CubeNerve.Int (ULift.up a') (ULift.up b'), iniU.{v} n s.1 = w.1 := by
    intro w
    have h2 : w.1.down < b'.castSucc := by
      have h := w.2.2
      change w.1.down < (Fin.last (n + 1)).succAbove b' at h
      rwa [Fin.succAbove_last] at h
    have h1 : a'.castSucc < w.1.down := by
      have h := w.2.1
      change (Fin.last (n + 1)).succAbove a' < w.1.down at h
      rwa [Fin.succAbove_last] at h
    obtain ⟨s, hs⟩ := Fin.exists_castSucc_eq.2 (h2.trans (Fin.castSucc_lt_last _)).ne
    refine ⟨⟨ULift.up s, ?_, ?_⟩, ?_⟩
    · change a' < s; rw [← Fin.castSucc_lt_castSucc_iff, hs]; exact h1
    · change s < b'; rw [← Fin.castSucc_lt_castSucc_iff, hs]; exact h2
    · rw [iniU_apply]; exact ULift.ext hs
  have := isIso_dir (iniU.{v} n) iniU_injective ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab' hfull
  have e1 : (⟨iniU.{v} n (ULift.up a')⟩ : T.{v} (n + 1)) = ⟨ULift.up a'.castSucc⟩ := by rw [iniU_apply]
  have e2 : (⟨iniU.{v} n (ULift.up b')⟩ : T.{v} (n + 1)) = ⟨ULift.up b'.castSucc⟩ := by rw [iniU_apply]
  have key' : ∀ (a₁ b₁ : T.{v} (n + 1)) (ea : (⟨iniU.{v} n (ULift.up a')⟩ : T.{v} (n + 1)) = a₁)
      (eb : (⟨iniU.{v} n (ULift.up b')⟩ : T.{v} (n + 1)) = b₁) (h₁ : a₁.as ≤ b₁.as)
      (hb₁ : b₁.as.down ≠ Fin.last (n + 1)),
      (toData _ O (TS σ)).f a₁ b₁ h₁ = toUnit _ ≫ eId SSet.{v} (ob x y n a₁) ≫
        eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (ob x y n a₁) q)
          ((ob_ne a₁ (ne_last_of_le h₁ hb₁)).trans (ob_ne b₁ hb₁).symm)) := by
    intro a₁ b₁ ea eb h₁ hb₁
    subst ea eb
    have hu : toUnit (Cube (CubeNerve.Int (⟨ULift.up a'⟩ : T.{v} n).as (⟨ULift.up b'⟩ : T.{v} n).as)) =
        dir (iniU.{v} n) ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab' ≫ toUnit _ := toUnit_unique _ _
    rw [hu, Category.assoc] at key
    exact ((cancel_epi _).1 key).symm
  exact key' _ _ e1 e2 h hb

lemma p0_le_pL : (⟨p0.{v} (n := n)⟩ : T.{v} (n + 1)).as ≤ (⟨pL⟩ : T.{v} (n + 1)).as := Fin.zero_le _

lemma ob_p0 : ob x y n ⟨p0.{v}⟩ = vo x := ob_ne _ zero_ne_last'

lemma ob_pL : ob x y n ⟨pL.{v}⟩ = vo y := ob_last _ rfl

/-- **The top cube map** `(Δ[1])ⁿ → K` of a simplex of `Map^R`. -/
noncomputable def topK (σ : (RMap x y).obj (op ⦋n⦌)) : Cube (CubeNerve.Int (p0.{v} (n := n)) pL) ⟶ KH x y :=
  (toData _ O (TS σ)).f ⟨p0⟩ ⟨pL⟩ p0_le_pL ≫
    eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (ob_p0 (x := x) (y := y) (n := n))
      (ob_pL (x := x) (y := y) (n := n)))

lemma pos_le_pL (j : Fin n) : (⟨pos.{v} j⟩ : T.{v} (n + 1)).as ≤ (⟨pL⟩ : T.{v} (n + 1)).as := (pos_lt_pL.{v} j).le

/-- **On the face `t_j = 1`, the top cube map is the interval starting at `j`.** -/
lemma glue_topK (σ : (RMap x y).obj (op ⦋n⦌)) (j : Fin n) :
    glue p0 (pos j) pL ≫ topK σ = snd _ _ ≫ (toData _ O (TS σ)).f ⟨pos j⟩ ⟨pL⟩ (pos_le_pL.{v} j) ≫
      eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (ob_ne _ (pos_ne_last.{v} j)) (ob_pL (x := x) (y := y) (n := n))) := by
  have hcomp : _ = _ ≫ eComp SSet.{v} (ob x y n ⟨p0⟩) (ob x y n ⟨pos j⟩) (ob x y n ⟨pL⟩) :=
    (toData _ O (TS σ)).comp ⟨p0⟩ ⟨pos j⟩ ⟨pL⟩ (p0_lt_pos.{v} j) (pos_lt_pL.{v} j)
  rw [fS_init σ ⟨p0⟩ ⟨pos j⟩ (p0_lt_pos.{v} j).le (pos_ne_last.{v} j)] at hcomp
  have h3 := hcomp.trans (unit_tensor_comp (ob_p0.trans (ob_ne _ (pos_ne_last.{v} j)).symm)
    ((toData _ O (TS σ)).f ⟨pos j⟩ ⟨pL⟩ (pos_le_pL.{v} j)))
  unfold topK
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ eqToHom _) h3).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))

lemma topK_split (σ : (RMap x y).obj (op ⦋n⦌)) (j : Fin n) {U : SimplexCategoryᵒᵖ}
    (X : (Cube (CubeNerve.Int (p0.{v} (n := n)) pL)).obj U) (hX : cv X ⟨pos j, p0_lt_pos.{v} j, pos_lt_pL.{v} j⟩ = CubeNerve.cst 1 U) :
    (topK σ).app U X = ((toData _ O (TS σ)).f ⟨pos j⟩ ⟨pL⟩ (pos_le_pL.{v} j) ≫
      eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (ob_ne _ (pos_ne_last.{v} j)) (ob_pL (x := x) (y := y) (n := n)))).app U
        ((rdR p0 (pos j) pL (p0_lt_pos.{v} j)).app U X) := by
  have := congrArg (fun F => F.app U (((rdL p0 (pos j) pL (pos_lt_pL.{v} j)).app U X, (rdR p0 (pos j) pL (p0_lt_pos.{v} j)).app U X) :
    (Cube (CubeNerve.Int p0 (pos j)) ⊗ Cube (CubeNerve.Int (pos j) pL) : SSet.{v}).obj U)) (glue_topK σ j)
  have e := glue_split p0 (pos j) pL (p0_lt_pos.{v} j) (pos_lt_pL.{v} j) X hX
  calc (topK σ).app U X = (topK σ).app U ((glue p0 (pos j) pL).app U
        (((rdL p0 (pos j) pL (pos_lt_pL.{v} j)).app U X, (rdR p0 (pos j) pL (p0_lt_pos.{v} j)).app U X) :
          (Cube (CubeNerve.Int p0 (pos j)) ⊗ Cube (CubeNerve.Int (pos j) pL) : SSet.{v}).obj U)) := by rw [e]
    _ = _ := this

/-- **The map** `Φ σ : Sⁿ₊ → K`: the top cube map descends to the pinched cube. -/
noncomputable def Phi (σ : (RMap x y).obj (op ⦋n⦌)) : SpU.{v} n ⟶ KH x y :=
  inv (nfPlusU.{v} n) ≫ qD n (eCube ≫ topK σ) fun {U z z'} h => by
    obtain ⟨j, hz, hz', hag⟩ := h
    change (topK σ).app U (eCube.app U z) = (topK σ).app U (eCube.app U z')
    rw [topK_split σ j _ (by rw [eCube_val, idx_pos]; exact isOne_eq_cst hz),
      topK_split σ j _ (by rw [eCube_val, idx_pos]; exact isOne_eq_cst hz')]
    congr 1
    funext w
    change z (idx _) = z' (idx _)
    apply hag
    have h1 : pos.{v} j < pos (idx ⟨w.1, (p0_lt_pos.{v} j).trans w.2.1, w.2.2⟩) := by
      rw [pos_idx]; exact w.2.1
    exact ((pos_lt_pos_iff _ _).1 h1).le

lemma nfU_Phi (σ : (RMap x y).obj (op ⦋n⦌)) : nfU.{v} n ≫ Phi σ = eCube ≫ topK σ := by
  unfold Phi
  rw [← Category.assoc, nfU_inv, qπ_qD]

/-- **The cube data of a map** `g : Sⁿ₊ → K`: identities between initial vertices, and the
padded normal form followed by `g` on the intervals ending at the final vertex. -/
noncomputable def Dg (g : SpU.{v} n ⟶ KH x y) : CubeData (Ps.{v} n) O where
  x := ob x y n
  f a b h := if hb : b.as.down = Fin.last (n + 1) ∧ a.as.down ≠ Fin.last (n + 1) then
      pad a.as b.as hb.1 ≫ nfU n ≫ g ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q)
        (ob_ne a hb.2).symm (ob_last b hb.1).symm)
    else toUnit _ ≫ eId SSet.{v} (ob x y n a) ≫
      eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (ob x y n a) q) (ob_same h hb))
  f_id a := by
    rw [dite_eq_right (fun hb => hb.2 hb.1)]
    simp
  comp a c b h₁ h₂ := by
    have hc : c.as.down ≠ Fin.last (n + 1) := fun e => by
      have : c.as.down < b.as.down := h₂
      rw [e] at this; exact absurd this (not_lt.2 (Fin.le_last _))
    have ha : a.as.down ≠ Fin.last (n + 1) := ne_last_of_le h₁.le hc
    rw [dite_eq_right (show ¬ (c.as.down = Fin.last (n + 1) ∧ a.as.down ≠ Fin.last (n + 1)) from fun hb => hc hb.1)]
    by_cases hb : b.as.down = Fin.last (n + 1)
    · rw [dite_eq_left ⟨hb, ha⟩, dite_eq_left ⟨hb, hc⟩]
      refine Eq.trans ?_ (unit_tensor_comp ((ob_ne a ha).trans (ob_ne c hc).symm) _).symm
      have := glue_pad_nf a.as c.as b.as h₁ h₂ hb
      simp only [Category.assoc] at this ⊢
      rw [reassoc_of% this, eqToHom_trans]
    · rw [dite_eq_right (fun h => hb h.1), dite_eq_right (fun h => hb h.1)]
      refine Eq.trans ?_ (unit_tensor_comp ((ob_ne a ha).trans (ob_ne c hc).symm) _).symm
      rw [← Category.assoc, toUnit_unique (glue _ _ _ ≫ toUnit _) (snd _ _ ≫ toUnit _)]
      simp only [Category.assoc, eqToHom_trans]
      congr 1
      exact idl_congr ((ob_ne a ha).trans (ob_ne c hc).symm) _ _

lemma Dg_f_init (g : SpU.{v} n ⟶ KH x y) (a b : T.{v} (n + 1)) (h : a.as ≤ b.as) (hb : b.as.down ≠ Fin.last (n + 1)) :
    (Dg g).f a b h = toUnit _ ≫ eId SSet.{v} (ob x y n a) ≫
      eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (ob x y n a) q)
        (ob_same h (fun h' => hb h'.1))) :=
  dite_eq_right (fun h' => hb h'.1)

lemma Dg_f_top (g : SpU.{v} n ⟶ KH x y) (a b : T.{v} (n + 1)) (h : a.as ≤ b.as) (hb : b.as.down = Fin.last (n + 1))
    (ha : a.as.down ≠ Fin.last (n + 1)) :
    (Dg g).f a b h = pad a.as b.as hb ≫ nfU n ≫ g ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q)
        (ob_ne a ha).symm (ob_last b hb).symm) :=
  dite_eq_left ⟨hb, ha⟩

lemma T0_eq (a b : T.{v} 0) : a = b := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
  rfl

lemma toData_T0 (G : EnrichedFunctor SSet.{v} (T.{v} 0) O) (a b : T.{v} 0) (hab : a.as ≤ b.as) :
    (toData _ O G).f a b hab = toUnit _ ≫ eId SSet.{v} (G.obj a) ≫
      eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (G.obj a) q) (congrArg G.obj (T0_eq a b))) := by
  obtain rfl := T0_eq a b
  rw [(toData _ O G).f_id a]
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- **The simplex of `Map^R` of a map** `g : Sⁿ₊ → K`. -/
noncomputable def Psi (g : SpU.{v} n ⟶ KH x y) : (RMap x y).obj (op ⦋n⦌) :=
  ⟨ofData _ O (Dg g), by
    have hne : ∀ t : T.{v} n, (⟨iniU.{v} n t.as⟩ : T.{v} (n + 1)).as.down ≠ Fin.last (n + 1) := fun t => by
      obtain ⟨⟨i⟩⟩ := t
      rw [iniU_apply]; exact pos_ne_last'.{v} i
    refine eq_of_toData (fun _ => vo x) (fun t => ob_ne _ (hne t)) (fun _ => rfl) fun a b hab => ?_
    have h1 := toData_comp (iniU.{v} n) (ofData _ O (Dg g)) a b hab
    rw [toData_ofData_f, Dg_f_init g _ _ _ (hne b)] at h1
    have h1' := h1.trans (comp_toUnit_assoc' _ _)
    have h2 := toData_cst ((hcNerve.{v, u} O).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) rfl a b hab rfl
    refine (congrArg (· ≫ eqToHom _) h1').trans ((?_ : _ = _).trans (congrArg (· ≫ eqToHom _) h2).symm)
    exact idl_congr' (ob_ne _ (hne a)) _ _ _ _, by
    refine eq_of_toData (G := (hcNerve.{v, u} O).map (fin n).op (ofData _ O (Dg g))) (G' := y) (fun _ => vo y)
      (fun t => ob_last (x := x) (y := y) (n := n) _ rfl) (fun t => congrArg y.obj (T0_eq t ⟨ULift.up 0⟩))
      fun a b hab => ?_
    refine (congrArg (· ≫ eqToHom _) (toData_T0 _ a b hab)).trans
      ((?_ : _ = _).trans (congrArg (· ≫ eqToHom _) (toData_T0 y a b hab)).symm)
    exact idl_congr' ((ob_last (x := x) (y := y) (n := n) _ rfl).trans (congrArg y.obj (T0_eq ⟨ULift.up 0⟩ a))) _ _ _ _⟩

lemma topK_Psi (g : SpU.{v} n ⟶ KH x y) : topK (Psi g) = pad p0 pL rfl ≫ nfU n ≫ g := by
  unfold topK TS
  refine (congrArg (· ≫ eqToHom _) (toData_tr _ _ _ _ _ _)).trans ?_
  change ((toData _ O (ofData _ O (Dg g))).f _ _ _ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [toData_ofData_f, Dg_f_top g _ _ _ rfl zero_ne_last']
  exact comp3_eqToHom3 _ _ _ _ _ _

/-- **`Φ ∘ Ψ = id`.** -/
theorem Phi_Psi (g : SpU.{v} n ⟶ KH x y) : Phi (Psi g) = g := by
  unfold Phi
  rw [IsIso.inv_comp_eq]
  apply qD_ext
  rw [qπ_qD, ← Category.assoc, qπ_nfPlusU, topK_Psi, ← Category.assoc, eCube_pad_zero, Category.id_comp]

lemma pad_pos_eCube_topK (σ : (RMap x y).obj (op ⦋n⦌)) (j : Fin n) :
    pad (pos j) pL rfl ≫ eCube ≫ topK σ = (toData _ O (TS σ)).f ⟨pos j⟩ ⟨pL⟩ (pos_le_pL.{v} j) ≫
      eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (ob_ne _ (pos_ne_last.{v} j))
        (ob_pL (x := x) (y := y) (n := n))) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => ?_)
  change (topK σ).app U ((eCube.{v}).app U ((pad (pos j) pL rfl).app U X)) = _
  rw [topK_split σ j _ (by rw [eCube_val, idx_pos, pad_val, dite_eq_right (lt_irrefl _), ite_eq_left rfl])]
  congr 1
  funext w
  change (pad (pos j) pL rfl).app U X (idx _) = cv X w
  rw [pad_val, dite_eq_left (by rw [pos_idx]; exact w.2.1)]
  congr 1
  exact Subtype.ext (pos_idx _)

lemma Dg_Phi_pos (σ : (RMap x y).obj (op ⦋n⦌)) (j : Fin n) (h : (⟨pos.{v} j⟩ : T.{v} (n + 1)).as ≤ (⟨pL⟩ : T.{v} (n + 1)).as) :
    (Dg (Phi σ)).f ⟨pos j⟩ ⟨pL⟩ h = (toData _ O (TS σ)).f ⟨pos j⟩ ⟨pL⟩ h := by
  rw [Dg_f_top _ _ _ _ rfl (pos_ne_last.{v} j)]
  have e1 : pad (pos j) pL rfl ≫ nfU n ≫ Phi σ = pad (pos j) pL rfl ≫ eCube ≫ topK σ := by rw [nfU_Phi]
  rw [reassoc_of% e1, reassoc_of% pad_pos_eCube_topK, eqToHom_trans]
  exact comp_eqToHom_self _ _

lemma Dg_Phi_p0 (σ : (RMap x y).obj (op ⦋n⦌)) (h : (⟨p0.{v}⟩ : T.{v} (n + 1)).as ≤ (⟨pL⟩ : T.{v} (n + 1)).as) :
    (Dg (Phi σ)).f ⟨p0⟩ ⟨pL⟩ h = (toData _ O (TS σ)).f ⟨p0⟩ ⟨pL⟩ h := by
  rw [Dg_f_top _ _ _ _ rfl zero_ne_last']
  have e1 : pad p0 pL rfl ≫ nfU n ≫ Phi σ = pad p0 pL rfl ≫ eCube ≫ topK σ := by rw [nfU_Phi]
  rw [reassoc_of% e1, reassoc_of% pad_eCube_zero]
  unfold topK
  rw [Category.assoc, eqToHom_trans]
  exact comp_eqToHom_self _ _

/-- **The cube data of `Φ σ` is that of `σ`.** -/
lemma Dg_Phi_f (σ : (RMap x y).obj (op ⦋n⦌)) (a b : T.{v} (n + 1)) (h : a.as ≤ b.as) :
    (Dg (Phi σ)).f a b h = (toData _ O (TS σ)).f a b h := by
  by_cases hb : b.as.down = Fin.last (n + 1)
  · by_cases ha : a.as.down = Fin.last (n + 1)
    · have hab : a = b := by
        obtain ⟨⟨a⟩⟩ := a; obtain ⟨⟨b⟩⟩ := b
        change a = _ at ha; change b = _ at hb
        rw [ha, hb]
      subst hab
      rw [(toData _ O (TS σ)).f_id a]
      exact (Dg (Phi σ)).f_id a
    · obtain ⟨⟨b⟩⟩ := b
      change b = _ at hb
      subst hb
      by_cases h0 : a.as.down = 0
      · obtain ⟨⟨a⟩⟩ := a
        change a = _ at h0
        subst h0
        exact Dg_Phi_p0 σ h
      · obtain ⟨j, hj⟩ := exists_pos a.as h0 ha
        obtain ⟨⟨a⟩⟩ := a
        have : a = (pos.{v} j).down := (congrArg ULift.down hj).symm
        subst this
        exact Dg_Phi_pos σ j h
  · rw [Dg_f_init _ _ _ _ hb, fS_init σ a b h hb]

/-- **`Ψ ∘ Φ = id`.** -/
theorem Psi_Phi (σ : (RMap x y).obj (op ⦋n⦌)) : Psi (Phi σ) = σ := by
  apply Subtype.ext
  refine eq_of_toData (ob x y n) (fun _ => rfl) (obj_eq σ) fun a b hab => ?_
  change (toData _ O (ofData _ O (Dg (Phi σ)))).f a b hab ≫ eqToHom _ = (toData _ O σ.1).f a b hab ≫ eqToHom _
  rw [toData_ofData_f, Dg_Phi_f]
  exact (comp_eqToHom_self _ _).trans (toData_tr _ _ _ _ _ _)

/-! ### Naturality -/

lemma nfU_ext {Y : SSet.{v}} {g g' : SpU.{v} n ⟶ Y} (h : nfU n ≫ g = nfU n ≫ g') : g = g' := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun F => ?_)
  rw [← nf_rep lab lab_ne_bot lab_surj F]
  exact congrArg (fun φ => φ.app U (rep lab F)) h

variable {m : ℕ}

/-- The extension `θ ⋆ [0]` on positions. -/
abbrev extU (θ : ⦋m⦌ ⟶ ⦋n⦌) : Ps.{v} m →o Ps.{v} n := (ext θ).toOrderHom.uliftMap

/-- `θ` on labels. -/
abbrev labU (θ : ⦋m⦌ ⟶ ⦋n⦌) : Lb.{v} m →o Lb.{v} n := θ.toOrderHom.uliftMap

lemma extU_castSucc (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    extU.{v} θ (ULift.up i.castSucc) = ULift.up (θ.toOrderHom i).castSucc := ULift.ext (ext_apply_castSucc θ i)

lemma extU_pL (θ : ⦋m⦌ ⟶ ⦋n⦌) : (extU.{v} θ pL).down = Fin.last (n + 1) := ext_apply_last θ

lemma extU_p0 (θ : ⦋m⦌ ⟶ ⦋n⦌) : extU.{v} θ p0 = ULift.up (θ.toOrderHom 0).castSucc := extU_castSucc θ 0

lemma extU_p0_ne (θ : ⦋m⦌ ⟶ ⦋n⦌) : (⟨extU.{v} θ p0⟩ : T.{v} (n + 1)).as.down ≠ Fin.last (n + 1) := by
  change (extU.{v} θ p0).down ≠ _
  rw [extU_p0]; exact (Fin.castSucc_lt_last _).ne

lemma ival_pad (a b : Ps.{v} n) (hb : b.down = Fin.last (n + 1)) {U : SimplexCategoryᵒᵖ}
    (X : (Cube (CubeNerve.Int a b)).obj U) (i : Fin n) (t : Fin (U.unop.len + 1)) :
    ival ((pad a b hb).app U X i) t =
      if h : a < pos i then ival (cv X ⟨pos i, h, pos_lt_of hb i⟩) t else if pos i = a then 1 else 0 := by
  rw [pad_val]
  split_ifs <;> rfl

/-- **The one-sets of the reindexed top cube** are the direct images. -/
lemma Aset_dir (θ : ⦋m⦌ ⟶ ⦋n⦌) {U : SimplexCategoryᵒᵖ} (z : (cube.{v} m).obj U) (t : Fin (U.unop.len + 1))
    (l : Lb.{v} n) :
    (l = ⊥ ∨ l ∈ Aset lab ((pad (extU θ p0) (extU θ pL) (extU_pL.{v} θ)).app U
        ((dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL).app U ((eCube.{v}).app U z))) t) ↔
      (l = ⊥ ∨ ∃ s, (s = ⊥ ∨ s ∈ Aset lab z t) ∧ labU θ s = l) := by
  classical
  set Y := (pad (extU θ p0) (extU θ pL) (extU_pL.{v} θ)).app U
    ((dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL).app U ((eCube.{v}).app U z)) with hY
  -- the image of the bottom
  have hbot : ULift.up (θ.toOrderHom 0) = ⊥ ∨ ULift.up (θ.toOrderHom 0) ∈ Aset lab Y t := by
    by_cases h0 : θ.toOrderHom 0 = 0
    · left; rw [h0]; rfl
    · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 h0
      refine Or.inr ((mem_Aset _ _ _ _).2 ⟨i, ?_, (ULift.ext hi : lab i = ULift.up (θ.toOrderHom 0))⟩)
      have hp : pos.{v} i = extU θ p0 := by rw [extU_p0]; exact ULift.ext (congrArg Fin.castSucc hi)
      rw [hY, ival_pad, dite_eq_right (by rw [hp]; exact lt_irrefl _), ite_eq_left hp]
  constructor
  · rintro (rfl | hl)
    · exact Or.inl rfl
    obtain ⟨i, hi, rfl⟩ := (mem_Aset _ _ _ _).1 hl
    right
    rw [hY, ival_pad] at hi
    split_ifs at hi with h1 h2
    · have hd := hi
      change (stdSimplex.objEquiv (cv ((dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL).app U ((eCube.{v}).app U z)) _)).toOrderHom t = 1 at hd
      rw [dir_val] at hd
      split_ifs at hd with hex
      · obtain ⟨s, hs, hz⟩ := hex
        refine ⟨lab (idx s), Or.inr ((mem_Aset _ _ _ _).2 ⟨idx s, hz, rfl⟩), ?_⟩
        have e1 : extU.{v} θ (pos (idx s)) = pos i := by rw [pos_idx]; exact hs
        rw [show pos (idx s) = ULift.up (idx s).succ.castSucc from rfl, extU_castSucc] at e1
        exact ULift.ext (Fin.castSucc_injective _ (congrArg ULift.down e1))
      · exact absurd hd (by decide)
    · refine ⟨⊥, Or.inl rfl, ?_⟩
      rw [extU_p0] at h2
      exact ULift.ext (Fin.castSucc_injective _ (congrArg ULift.down h2)).symm
    · exact absurd hi (by decide)
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    rcases ha with rfl | ha
    · exact hbot
    obtain ⟨k, hk, rfl⟩ := (mem_Aset _ _ _ _).1 ha
    by_cases heq : θ.toOrderHom k.succ = θ.toOrderHom 0
    · change ULift.up (θ.toOrderHom k.succ) = ⊥ ∨ ULift.up (θ.toOrderHom k.succ) ∈ _
      rw [heq]; exact hbot
    · have hlt : θ.toOrderHom 0 < θ.toOrderHom k.succ :=
        lt_of_le_of_ne (θ.toOrderHom.monotone (Fin.zero_le _)) (Ne.symm heq)
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt))
      refine Or.inr ((mem_Aset _ _ _ _).2 ⟨i, ?_, (ULift.ext hi : lab i = labU θ (lab k))⟩)
      have hp : extU.{v} θ p0 < pos i := by
        rw [extU_p0]
        change (θ.toOrderHom 0).castSucc < i.succ.castSucc
        rw [Fin.castSucc_lt_castSucc_iff, hi]; exact hlt
      rw [hY, ival_pad, dite_eq_left hp]
      change (stdSimplex.objEquiv (cv ((dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL).app U ((eCube.{v}).app U z)) _)).toOrderHom t = 1
      rw [dir_val, ite_eq_left]
      refine ⟨⟨pos k, p0_lt_pos.{v} k, pos_lt_pL.{v} k⟩, ?_, ?_⟩
      · change extU.{v} θ (ULift.up k.succ.castSucc) = pos i
        rw [extU_castSucc]; exact ULift.ext (congrArg Fin.castSucc hi.symm)
      · change ival (z (idx _)) t = 1
        rw [idx_pos]; exact hk

/-- **Reindexing the top cube is the direct image of normal flags.** -/
lemma nfU_flagMap (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    nfU.{v} m ≫ flagMap (labU θ) = eCube ≫ dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL ≫
      pad (extU θ p0) (extU θ pL) (extU_pL.{v} θ) ≫ nfU n := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact (nf_eq_image lab lab (labU θ) z _ (Aset_dir θ z)).symm

lemma pad_Phi (σ : (RMap x y).obj (op ⦋n⦌)) (a b : T.{v} (n + 1)) (h : a.as ≤ b.as) (hb : b.as.down = Fin.last (n + 1))
    (ha : a.as.down ≠ Fin.last (n + 1)) :
    pad a.as b.as hb ≫ nfU n ≫ Phi σ = (toData _ O (TS σ)).f a b h ≫
      eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (ob_ne a ha) (ob_last b hb)) :=
  eq_comp_eqToHom_of _ _ _ ((Dg_f_top (Phi σ) a b h hb ha).symm.trans (Dg_Phi_f σ a b h))

lemma le_extU (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (⟨extU.{v} θ p0⟩ : T.{v} (n + 1)).as ≤ (⟨extU.{v} θ pL⟩ : T.{v} (n + 1)).as := (extU θ).monotone (Fin.zero_le _)

/-- **The top cube of an operator image** is the direct image followed by the interval cube. -/
lemma topK_map (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (RMap x y).obj (op ⦋n⦌)) :
    topK ((RMap x y).map θ.op σ) = dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL ≫ (toData _ O (TS σ)).f ⟨extU θ p0⟩ ⟨extU θ pL⟩
      (le_extU.{v} θ) ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q) (ob_ne _ (extU_p0_ne.{v} θ))
        (ob_last _ (extU_pL.{v} θ))) := by
  have h1 := toData_tr ((RMap x y).map θ.op σ).1 (ob x y m) (obj_eq _) ⟨p0⟩ ⟨pL⟩ p0_le_pL
  have h2 : (toData _ O ((RMap x y).map θ.op σ).1).f ⟨p0⟩ ⟨pL⟩ p0_le_pL =
      dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL ≫ (toData _ O σ.1).f ⟨extU θ p0⟩ ⟨extU θ pL⟩ (le_extU.{v} θ) :=
    toData_comp (extU θ) σ.1 ⟨p0⟩ ⟨pL⟩ p0_le_pL
  have h3 := toData_tr σ.1 (ob x y n) (obj_eq σ) ⟨extU θ p0⟩ ⟨extU θ pL⟩ (le_extU.{v} θ)
  unfold topK
  refine (congrArg (· ≫ eqToHom _) (h1.trans (congrArg (· ≫ eqToHom _) h2))).trans ?_
  change _ = _ ≫ (toData _ O (tr σ.1 (ob x y n) (obj_eq σ))).f _ _ _ ≫ _
  rw [h3]
  exact reassoc_eqToHom _ _ _ _ _ _

/-- **`Φ` is simplicial**: operators on `Map^R` correspond to direct images of normal flags. -/
theorem Phi_natural (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (RMap x y).obj (op ⦋n⦌)) :
    Phi ((RMap x y).map θ.op σ) = flagMap (labU θ) ≫ Phi σ := by
  apply nfU_ext
  rw [nfU_Phi, ← Category.assoc, nfU_flagMap, Category.assoc, Category.assoc, Category.assoc,
    pad_Phi σ ⟨extU θ p0⟩ ⟨extU θ pL⟩ (le_extU.{v} θ) (extU_pL.{v} θ) (extU_p0_ne.{v} θ), topK_map]

/-- **The degreewise identification** `Map^R_{N_hc C}(x, y)_n ≃ Hom(Sⁿ₊, C(x, y))`. -/
noncomputable def rightMapEquiv (U : SimplexCategoryᵒᵖ) : (RMap x y).obj U ≃ (RS.{v, u} (KH x y)).obj U where
  toFun σ := ULift.up (Phi σ)
  invFun g := Psi g.down
  left_inv σ := Psi_Phi σ
  right_inv g := ULift.ext (Phi_Psi g.down)

/-- **`Map^R_{N_hc C}(x, y) ≅ R_{S₊} C(x, y)`** as simplicial sets. -/
noncomputable def rightMapIso : RMap x y ≅ RS.{v, u} (KH x y) :=
  NatIso.ofComponents (fun U => (rightMapEquiv U).toIso) (fun {U V} θ => by
    ext σ
    exact ULift.ext (Phi_natural θ.unop σ))

lemma rightMapIso_hom_app {U : SimplexCategoryᵒᵖ} (σ : (RMap x y).obj U) :
    ((rightMapIso (x := x) (y := y)).hom.app U σ).down = Phi σ := rfl

end Coherent


end CoherentMapRes

end StableAdams.SectionedFibrationClassification
