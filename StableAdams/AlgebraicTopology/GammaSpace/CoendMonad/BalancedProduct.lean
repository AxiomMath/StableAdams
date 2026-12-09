module

public import StableAdams.CategoryTheory.Operad.BarrattEccles
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Balanced products `W ×_G Z` and weak invariance of `EG ×_G Z`

For a group `G`, a simplicial set `W` with a right `G`-action and a simplicial set `Z` with a left
`G`-action (degreewise, commuting with all simplicial operators), the balanced product
`W ×_G Z` is the degreewise quotient of `W × Z` by `(w·g, z) ∼ (w, g·z)` (`Bal`).

* `Bal.mk_eq_mk_iff`: `[w, z] = [w', z'] ↔ ∃ g, w = w'·g ∧ g·z = z'` (one group element);
* `Bal.map`: functoriality in equivariant maps of either factor;
* `EG = tup G` (the chaotic nerve, `RelativeCategoryHammocks.BarrattEccles.tup`) with the right action
  `(c·g)_t = g⁻¹ c_t` (the Barratt–Eccles relabelling convention);
* `bal_tup_weak`: **an equivariant weak equivalence `Z → Z'` induces a weak equivalence
  `EG ×_G Z → EG ×_G Z'`**, with no freeness assumption on the action on `Z`. Proof: the diagonal
  of the bisimplicial set `(q, r) ↦ (EG)_q ×_G Z_r`, whose `q`-th row is `I_q × Z` with
  `I_q = {c ∈ G^{q+1} | c_0 = 1}` (fix the first coordinate), and diagonal invariance;
* `bal_weak_of_iso`: the same for any right `G`-simplicial set equivariantly isomorphic to `EG`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Orbit

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles

variable {G : Type} [Group G]

/-- A right `G`-action on a simplicial set, commuting with all simplicial operators. -/
structure RAct (G : Type) [Group G] (W : SSet.{0}) where
  /-- The action. -/
  act : ∀ {k : SimplexCategoryᵒᵖ}, W.obj k → G → W.obj k
  act_one : ∀ {k : SimplexCategoryᵒᵖ} (w : W.obj k), act w 1 = w
  act_mul : ∀ {k : SimplexCategoryᵒᵖ} (w : W.obj k) (g h : G), act (act w g) h = act w (g * h)
  natural : ∀ {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (w : W.obj k) (g : G),
    W.map θ (act w g) = act (W.map θ w) g

/-- A left `G`-action on a simplicial set, commuting with all simplicial operators. -/
structure LAct (G : Type) [Group G] (Z : SSet.{u}) where
  /-- The action. -/
  act : ∀ {k : SimplexCategoryᵒᵖ}, G → Z.obj k → Z.obj k
  one_act : ∀ {k : SimplexCategoryᵒᵖ} (z : Z.obj k), act 1 z = z
  mul_act : ∀ {k : SimplexCategoryᵒᵖ} (g h : G) (z : Z.obj k), act g (act h z) = act (g * h) z
  natural : ∀ {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (g : G) (z : Z.obj k),
    Z.map θ (act g z) = act g (Z.map θ z)

variable {W W' : SSet.{0}} {Z Z' : SSet.{u}}

/-- The balanced relation `(w·g, z) ∼ (w, g·z)`. -/
inductive BalRel (ρ : RAct G W) (lz : LAct G Z) (k : SimplexCategoryᵒᵖ) :
    W.obj k × Z.obj k → W.obj k × Z.obj k → Prop where
  | mk (w : W.obj k) (g : G) (z : Z.obj k) : BalRel ρ lz k (ρ.act w g, z) (w, lz.act g z)

/-- The degreewise balanced product. -/
def BalSet (ρ : RAct G W) (lz : LAct G Z) (k : SimplexCategoryᵒᵖ) : Type u :=
  Quot (BalRel ρ lz k)

variable (ρ : RAct G W) (lz : LAct G Z)

/-- The class `[w, z]`. -/
def BalSet.mk {k : SimplexCategoryᵒᵖ} (w : W.obj k) (z : Z.obj k) : BalSet ρ lz k :=
  Quot.mk _ (w, z)

variable {ρ lz}

lemma BalSet.mk_rel {k : SimplexCategoryᵒᵖ} (w : W.obj k) (g : G) (z : Z.obj k) :
    BalSet.mk ρ lz (ρ.act w g) z = BalSet.mk ρ lz w (lz.act g z) :=
  Quot.sound (BalRel.mk w g z)

lemma BalSet.ind {k : SimplexCategoryᵒᵖ} {P : BalSet ρ lz k → Prop}
    (h : ∀ w z, P (BalSet.mk ρ lz w z)) (y : BalSet ρ lz k) : P y := by
  obtain ⟨⟨w, z⟩, rfl⟩ := Quot.mk_surjective y
  exact h w z

/-- The orbit relation, an equivalence relation. -/
def orbRel (ρ : RAct G W) (lz : LAct G Z) (k : SimplexCategoryᵒᵖ) (a b : W.obj k × Z.obj k) :
    Prop :=
  ∃ g : G, a.1 = ρ.act b.1 g ∧ lz.act g a.2 = b.2

lemma orbRel_equiv (k : SimplexCategoryᵒᵖ) : Equivalence (orbRel ρ lz k) where
  refl a := ⟨1, (ρ.act_one _).symm, lz.one_act _⟩
  symm := by
    rintro ⟨w, z⟩ ⟨w', z'⟩ ⟨g, h1, h2⟩
    change w = ρ.act w' g at h1
    change lz.act g z = z' at h2
    refine ⟨g⁻¹, ?_, ?_⟩
    · change w' = ρ.act w g⁻¹
      rw [h1, ρ.act_mul, mul_inv_cancel, ρ.act_one]
    · change lz.act g⁻¹ z' = z
      rw [← h2]
      change lz.act g⁻¹ (lz.act g z) = z
      rw [lz.mul_act, inv_mul_cancel, lz.one_act]
  trans := by
    rintro ⟨w, z⟩ ⟨w', z'⟩ ⟨w'', z''⟩ ⟨g, h1, h2⟩ ⟨h, h3, h4⟩
    refine ⟨h * g, ?_, ?_⟩
    · change w = ρ.act w'' (h * g)
      change w = ρ.act w' g at h1
      change w' = ρ.act w'' h at h3
      rw [h1, h3, ρ.act_mul]
    · change lz.act (h * g) z = z''
      change lz.act g z = z' at h2
      change lz.act h z' = z'' at h4
      rw [← lz.mul_act, h2, h4]

/-- **Equality of classes is witnessed by a single group element.** -/
theorem BalSet.mk_eq_mk_iff {k : SimplexCategoryᵒᵖ} (w w' : W.obj k) (z z' : Z.obj k) :
    BalSet.mk ρ lz w z = BalSet.mk ρ lz w' z' ↔ ∃ g : G, w = ρ.act w' g ∧ lz.act g z = z' := by
  constructor
  · intro h
    have key : ∀ a b : W.obj k × Z.obj k, Relation.EqvGen (BalRel ρ lz k) a b → orbRel ρ lz k a b := by
      intro a b hab
      induction hab with
      | rel a b h =>
        cases h with
        | mk w g z => exact ⟨g, rfl, rfl⟩
      | refl a => exact (orbRel_equiv k).refl a
      | symm a b _ ih => exact (orbRel_equiv k).symm ih
      | trans a b c _ _ ih1 ih2 => exact (orbRel_equiv k).trans ih1 ih2
    exact key _ _ (Quot.eqvGen_exact h)
  · rintro ⟨g, rfl, rfl⟩
    exact BalSet.mk_rel w' g z

/-- Lifting along the quotient. -/
def BalSet.lift {k : SimplexCategoryᵒᵖ} {β : Sort*} (f : W.obj k → Z.obj k → β)
    (hf : ∀ w g z, f (ρ.act w g) z = f w (lz.act g z)) : BalSet ρ lz k → β :=
  Quot.lift (fun a => f a.1 a.2) fun _ _ h => by
    cases h with
    | mk w g z => exact hf w g z

@[simp] lemma BalSet.lift_mk {k : SimplexCategoryᵒᵖ} {β : Sort*} (f : W.obj k → Z.obj k → β) (hf)
    (w : W.obj k) (z : Z.obj k) : BalSet.lift (ρ := ρ) (lz := lz) f hf (BalSet.mk ρ lz w z) = f w z :=
  rfl

/-- Simplicial operators on the balanced product. -/
def BalSet.smap {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) : BalSet ρ lz k → BalSet ρ lz l :=
  BalSet.lift (fun w z => BalSet.mk ρ lz (W.map θ w) (Z.map θ z)) fun w g z => by
    rw [ρ.natural, lz.natural, BalSet.mk_rel]

variable (ρ lz)

/-- **The balanced product `W ×_G Z`.** -/
def Bal : SSet.{u} where
  obj k := BalSet ρ lz k
  map θ := TypeCat.ofHom (BalSet.smap θ)
  map_id k := by
    ext y
    induction y using BalSet.ind with
    | h w z =>
      change BalSet.mk ρ lz (W.map (𝟙 k) w) (Z.map (𝟙 k) z) = _
      simp only [CategoryTheory.Functor.map_id]
      rfl
  map_comp θ θ' := by
    ext y
    induction y using BalSet.ind with
    | h w z =>
      change BalSet.mk ρ lz (W.map (θ ≫ θ') w) (Z.map (θ ≫ θ') z) = _
      simp only [CategoryTheory.Functor.map_comp]
      rfl

lemma Bal_map_mk {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (w : W.obj k) (z : Z.obj k) :
    (Bal ρ lz).map θ (BalSet.mk ρ lz w z) = BalSet.mk ρ lz (W.map θ w) (Z.map θ z) := rfl

variable {ρ lz}

/-- An equivariant map of left `G`-simplicial sets. -/
def LEquivariant (lz : LAct G Z) (μ : LAct G Z') (f : Z ⟶ Z') : Prop :=
  ∀ {k : SimplexCategoryᵒᵖ} (g : G) (z : Z.obj k), f.app k (lz.act g z) = μ.act g (f.app k z)

/-- An equivariant map of right `G`-simplicial sets. -/
def REquivariant (ρ : RAct G W) (σ : RAct G W') (f : W ⟶ W') : Prop :=
  ∀ {k : SimplexCategoryᵒᵖ} (w : W.obj k) (g : G), f.app k (ρ.act w g) = σ.act (f.app k w) g

/-- Functoriality of `W ×_G Z` in both factors. -/
def Bal.map {σ : RAct G W'} {μ : LAct G Z'} (a : W ⟶ W') (f : Z ⟶ Z')
    (ha : REquivariant ρ σ a) (hf : LEquivariant lz μ f) : Bal ρ lz ⟶ Bal σ μ where
  app k := TypeCat.ofHom (BalSet.lift (fun w z => BalSet.mk σ μ (a.app k w) (f.app k z))
    fun w g z => by rw [ha, hf, BalSet.mk_rel])
  naturality k l θ := by
    ext y
    induction y using BalSet.ind with
    | h w z =>
      change BalSet.mk σ μ (a.app l (W.map θ w)) (f.app l (Z.map θ z)) =
        BalSet.mk σ μ (W'.map θ (a.app k w)) (Z'.map θ (f.app k z))
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]

lemma Bal.map_mk {σ : RAct G W'} {μ : LAct G Z'} (a : W ⟶ W') (f : Z ⟶ Z')
    (ha : REquivariant ρ σ a) (hf : LEquivariant lz μ f) {k : SimplexCategoryᵒᵖ}
    (w : W.obj k) (z : Z.obj k) :
    (Bal.map a f ha hf).app k (BalSet.mk ρ lz w z) = BalSet.mk σ μ (a.app k w) (f.app k z) := rfl

/-! ### `EG = tup G` and the bisimplicial argument -/

variable (G) in
/-- The right action of `G` on `EG = tup G`: `(c·g)_t = g⁻¹ c_t`. -/
def tupAct : RAct G (tup G) where
  act c g := fun t => g⁻¹ * c t
  act_one c := funext fun t => by simp
  act_mul c g h := funext fun t => by simp [mul_assoc]
  natural _ _ _ := rfl

/-- The row quotient type. -/
def RowSet (lz : LAct G Z) (q r : SimplexCategoryᵒᵖ) : Type u :=
  Quot (fun a b : (tup G).obj q × Z.obj r => ∃ (c : (tup G).obj q) (g : G) (z : Z.obj r),
    a = ((tupAct G).act c g, z) ∧ b = (c, lz.act g z))

/-- The class in a row. -/
def RowSet.mk (lz : LAct G Z) {q r : SimplexCategoryᵒᵖ} (c : (tup G).obj q) (z : Z.obj r) :
    RowSet lz q r := Quot.mk _ (c, z)

lemma RowSet.mk_rel {q r : SimplexCategoryᵒᵖ} (c : (tup G).obj q) (g : G) (z : Z.obj r) :
    RowSet.mk lz ((tupAct G).act c g) z = RowSet.mk lz c (lz.act g z) :=
  Quot.sound ⟨c, g, z, rfl, rfl⟩

lemma RowSet.ind {q r : SimplexCategoryᵒᵖ} {P : RowSet lz q r → Prop}
    (h : ∀ c z, P (RowSet.mk lz c z)) (y : RowSet lz q r) : P y := by
  obtain ⟨⟨c, z⟩, rfl⟩ := Quot.mk_surjective y
  exact h c z

/-- Lifting from a row. -/
def RowSet.lift {q r : SimplexCategoryᵒᵖ} {β : Sort*} (f : (tup G).obj q → Z.obj r → β)
    (hf : ∀ c g z, f ((tupAct G).act c g) z = f c (lz.act g z)) : RowSet lz q r → β :=
  Quot.lift (fun a => f a.1 a.2) fun _ _ h => by
    obtain ⟨c, g, z, rfl, rfl⟩ := h
    exact hf c g z

/-- The bisimplicial set `(q, r) ↦ (EG)_q ×_G Z_r`. -/
def bis (lz : LAct G Z) : Bisimplicial.BisSet.{u} where
  obj q :=
    { obj r := RowSet lz q r
      map θ := TypeCat.ofHom (RowSet.lift (fun c z => RowSet.mk lz c (Z.map θ z))
        fun c g z => by rw [lz.natural, RowSet.mk_rel])
      map_id r := by
        ext y
        induction y using RowSet.ind with
        | h c z => change RowSet.mk lz c (Z.map (𝟙 r) z) = _; rw [CategoryTheory.Functor.map_id]; rfl
      map_comp θ θ' := by
        ext y
        induction y using RowSet.ind with
        | h c z =>
          change RowSet.mk lz c (Z.map (θ ≫ θ') z) = _; rw [CategoryTheory.Functor.map_comp]; rfl }
  map θ :=
    { app r := TypeCat.ofHom (RowSet.lift (fun c z => RowSet.mk lz ((tup G).map θ c) z)
        fun c g z => by
          change RowSet.mk lz ((tupAct G).act c g ∘ _) z = _
          rw [← RowSet.mk_rel]; rfl)
      naturality r r' θ' := by
        ext y
        induction y using RowSet.ind with
        | h c z => rfl }
  map_id q := by
    ext r y
    induction y using RowSet.ind with
    | h c z => rfl
  map_comp θ θ' := by
    ext r y
    induction y using RowSet.ind with
    | h c z => rfl

/-- The map of bisimplicial sets induced by an equivariant map. -/
def bisMap {μ : LAct G Z'} (f : Z ⟶ Z') (hf : LEquivariant lz μ f) : bis lz ⟶ bis μ where
  app q :=
    { app r := TypeCat.ofHom (RowSet.lift (fun c z => RowSet.mk μ c (f.app r z))
        fun c g z => by rw [hf, RowSet.mk_rel])
      naturality r r' θ := by
        ext y
        induction y using RowSet.ind with
        | h c z =>
          change RowSet.mk μ c (f.app r' (Z.map θ z)) = RowSet.mk μ c (Z'.map θ (f.app r z))
          rw [NatTrans.naturality_apply] }
  naturality q q' θ := by
    ext r y
    induction y using RowSet.ind with
    | h c z => rfl

/-- The normalized first coordinates `I_q = {c ∈ G^{q+1} | c_0 = 1}`. -/
def Idx (G : Type) [Group G] (q : SimplexCategoryᵒᵖ) : Type :=
  {c : (tup G).obj q // c 0 = 1}

/-- Normalization of the first coordinate. -/
def norm {q : SimplexCategoryᵒᵖ} (c : (tup G).obj q) : Idx G q :=
  ⟨fun t => (c 0)⁻¹ * c t, by simp⟩

/-- The row `q` is `I_q × Z`. -/
def rowEquiv (lz : LAct G Z) (q r : SimplexCategoryᵒᵖ) :
    RowSet lz q r ≃ ULift.{u} (Idx G q) × Z.obj r where
  toFun := RowSet.lift (fun c z => (ULift.up (norm c), lz.act (c 0)⁻¹ z)) fun c g z => by
    refine Prod.ext (ULift.ext (Subtype.ext (funext fun t => ?_))) ?_
    · change ((g⁻¹ * c 0)⁻¹ * (g⁻¹ * c t)) = (c 0)⁻¹ * c t
      group
    · change lz.act (g⁻¹ * c 0)⁻¹ z = lz.act (c 0)⁻¹ (lz.act g z)
      rw [lz.mul_act]
      congr 1
      group
  invFun a := RowSet.mk lz a.1.down.1 a.2
  left_inv y := by
    induction y using RowSet.ind with
    | h c z =>
      change RowSet.mk lz (fun t => (c 0)⁻¹ * c t) (lz.act (c 0)⁻¹ z) = RowSet.mk lz c z
      have : (fun t => (c 0)⁻¹ * c t) = (tupAct G).act c (c 0) := rfl
      rw [this, RowSet.mk_rel, lz.mul_act, mul_inv_cancel, lz.one_act]
  right_inv a := by
    obtain ⟨⟨⟨c, hc⟩⟩, z⟩ := a
    refine Prod.ext (ULift.ext (Subtype.ext (funext fun t => ?_))) ?_
    · change (c 0)⁻¹ * c t = c t
      rw [hc, inv_one, one_mul]
    · change lz.act (c 0)⁻¹ z = z
      rw [hc, inv_one, lz.one_act]

/-- The row `q` as the product `I_q × Z`, an isomorphism of simplicial sets. -/
def rowIso (lz : LAct G Z) (q : SimplexCategoryᵒᵖ) :
    (bis lz).obj q ≅ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Idx G q)) ⊗ Z :=
  NatIso.ofComponents (fun r => (rowEquiv lz q r).toIso) fun {r r'} θ => by
    ext y
    induction y using RowSet.ind with
    | h c z =>
      change (ULift.up (norm c), lz.act (c 0)⁻¹ (Z.map θ z)) =
        (ULift.up (norm c), Z.map θ (lz.act (c 0)⁻¹ z))
      rw [lz.natural]

lemma rowIso_naturality {μ : LAct G Z'} (f : Z ⟶ Z') (hf : LEquivariant lz μ f)
    (q : SimplexCategoryᵒᵖ) :
    (bisMap f hf).app q ≫ (rowIso μ q).hom = (rowIso lz q).hom ≫ (_ ◁ f) := by
  ext r y <;> induction y using RowSet.ind with
  | h c z => ?_
  · rfl
  · exact (hf (c 0)⁻¹ z).symm

/-- The diagonal of `bis` is `EG ×_G Z`. -/
def diagIso (lz : LAct G Z) : Bisimplicial.diag.obj (bis lz) ≅ Bal (tupAct G) lz :=
  NatIso.ofComponents (fun k => Equiv.toIso
    { toFun := RowSet.lift (fun c z => BalSet.mk (tupAct G) lz c z) fun c g z =>
        BalSet.mk_rel c g z
      invFun := BalSet.lift (fun c z => RowSet.mk lz c z) fun c g z => RowSet.mk_rel c g z
      left_inv := fun y => by induction y using RowSet.ind with | h c z => rfl
      right_inv := fun y => by induction y using BalSet.ind with | h c z => rfl })
    fun {k l} θ => by
      ext y
      induction y using RowSet.ind with
      | h c z => rfl

lemma diagIso_naturality {μ : LAct G Z'} (f : Z ⟶ Z') (hf : LEquivariant lz μ f)
    (h1 : REquivariant (tupAct G) (tupAct G) (𝟙 _)) :
    Bisimplicial.diag.map (bisMap f hf) ≫ (diagIso μ).hom =
      (diagIso lz).hom ≫ Bal.map (𝟙 _) f h1 hf := by
  ext k y
  induction y using RowSet.ind with
  | h c z => rfl

lemma rEquivariant_id (ρ : RAct G W) : REquivariant ρ ρ (𝟙 W) := fun _ _ => rfl

lemma lEquivariant_id (lz : LAct G Z) : LEquivariant lz lz (𝟙 Z) := fun _ _ => rfl

/-- **`EG ×_G (-)` preserves weak equivalences** of left `G`-simplicial sets, for an arbitrary
(not necessarily free) action on `Z`. -/
theorem bal_tup_weak {μ : LAct G Z'} (f : Z ⟶ Z') (hf : LEquivariant lz μ f)
    (hw : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (Bal.map (𝟙 (tup G)) f (rEquivariant_id (tupAct G)) hf) := by
  have hrow : ∀ q, SSetW.IsWeakEquivalence ((bisMap f hf).app q) := by
    intro q
    have e : (bisMap f hf).app q =
        (rowIso lz q).hom ≫ (_ ◁ f) ≫ (rowIso μ q).inv := by
      rw [← Category.assoc, ← rowIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp
      ((SSetW.isWeakEquivalence_whiskerLeft hw _).comp (SSetW.isWeakEquivalence_of_isIso _))
  have hd := Diagonal.diag_weakEquivalence_of_levelwise (bisMap f hf) hrow
  have e : Bal.map (𝟙 (tup G)) f (rEquivariant_id (tupAct G)) hf =
      (diagIso lz).inv ≫ Bisimplicial.diag.map (bisMap f hf) ≫ (diagIso μ).hom := by
    rw [diagIso_naturality f hf (rEquivariant_id _), Iso.inv_hom_id_assoc]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    (hd.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- **Transport**: for a right `G`-simplicial set `W` equivariantly isomorphic to `EG`, the functor
`W ×_G (-)` preserves weak equivalences. -/
theorem bal_weak_of_iso (ρ : RAct G W) (e : W ≅ tup G) (he : REquivariant ρ (tupAct G) e.hom)
    {μ : LAct G Z'} (f : Z ⟶ Z') (hf : LEquivariant lz μ f) (hw : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (Bal.map (𝟙 W) f (rEquivariant_id ρ) hf) := by
  have hinv : ∀ (k : SimplexCategoryᵒᵖ) (c : (tup G).obj k), e.hom.app k (e.inv.app k c) = c :=
    fun k c => by rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]; rfl
  have he' : REquivariant (tupAct G) ρ e.inv := by
    intro k c g
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app k)).1
    rw [hinv, he, hinv]
  have hhom : ∀ (k : SimplexCategoryᵒᵖ) (w : W.obj k), e.inv.app k (e.hom.app k w) = w :=
    fun k w => by rw [← NatTrans.comp_app_apply, Iso.hom_inv_id]; rfl
  have h1 : Bal.map (𝟙 W) f (rEquivariant_id ρ) hf =
      Bal.map e.hom (𝟙 Z) he (lEquivariant_id lz) ≫
        Bal.map (𝟙 (tup G)) f (rEquivariant_id (tupAct G)) hf ≫
          Bal.map e.inv (𝟙 Z') he' (lEquivariant_id μ) := by
    ext k y
    induction y using BalSet.ind with
    | h w z =>
      change BalSet.mk ρ μ w (f.app k z) = BalSet.mk ρ μ (e.inv.app k (e.hom.app k w)) (f.app k z)
      rw [hhom]
  have iso1 : IsIso (Bal.map e.hom (𝟙 Z) he (lEquivariant_id lz)) :=
    ⟨Bal.map e.inv (𝟙 Z) he' (lEquivariant_id lz), by
      ext k y; induction y using BalSet.ind with
      | h w z => exact congrArg (fun w => BalSet.mk ρ lz w z) (hhom k w), by
      ext k y; induction y using BalSet.ind with
      | h w z => exact congrArg (fun w => BalSet.mk (tupAct G) lz w z) (hinv k w)⟩
  have iso2 : IsIso (Bal.map e.inv (𝟙 Z') he' (lEquivariant_id μ)) :=
    ⟨Bal.map e.hom (𝟙 Z') he (lEquivariant_id μ), by
      ext k y; induction y using BalSet.ind with
      | h w z => exact congrArg (fun w => BalSet.mk (tupAct G) μ w z) (hinv k w), by
      ext k y; induction y using BalSet.ind with
      | h w z => exact congrArg (fun w => BalSet.mk ρ μ w z) (hhom k w)⟩
  rw [h1]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    ((bal_tup_weak f hf hw).comp (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Orbit
