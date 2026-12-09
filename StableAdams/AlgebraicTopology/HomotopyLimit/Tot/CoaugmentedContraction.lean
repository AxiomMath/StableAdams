module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Contracting a coaugmented totalization: the common core

Let `Z` be an augmented cosimplicial simplicial set (Mathlib's `CosimplicialObject.Augmented`):
`A = A`, `Z^n = Z.obj ⦋n⦌`, and the coaugmentation `u_n = ε.app ⦋n⦌ : A ⟶ Z^n`
satisfies `u_n ≫ Z(α) = u_m` for every `α : [n] ⟶ [m]`.

The data `Core ε` packages what the proof uses about either splitting convention: maps
`q₀ : Z^0 ⟶ A`, `q n : Z^{n+1} ⟶ Z^n` with `u_0 ≫ q₀ = 𝟙`, an ordinal shift `α ↦ α'` with
`Z(α') ≫ q m = q n ≫ Z(α)`, and the maps `κ_n : Δ[1] ⊗ Δ[n] ⟶ Δ[n+1]` with their endpoint
formulas. From it we build the retraction `p : Tot Z ⟶ A`, the homotopy
`H : Tot Z ⊗ Δ[1] ⟶ Tot Z`, `H_n(z, λ)(s, v) = q_n z_{n+1}(s, κ_n(λ s, v))`, and prove
`a ≫ p = 𝟙`, both endpoint formulas and that `H` is constant on the image of `a`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SplitAugmentedTot

open SSet StableAdams.ArithmeticFractureSquare.Totalization

variable {A : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
  (ε : (CosimplicialObject.const SSet.{u}).obj A ⟶ Z)

/-- The degree-`n` coaugmentation `u_n : A ⟶ Z^n`. -/
abbrev coaug (n : ℕ) : A ⟶ Z.obj ⦋n⦌ := ε.app ⦋n⦌

/-- `u_n ≫ Z(α) = u_m` for every ordinal map `α : [n] ⟶ [m]`. -/
@[reassoc]
lemma coaug_map {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : coaug ε n ≫ Z.map α = coaug ε m := by
  have h := ε.naturality α
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h
  exact h.symm

/-- The actual augmentation map `a : A ⟶ Tot Z`, `x ↦ (u_n x)_n`, independent of the second
coordinate. -/
def augmentation : A ⟶ Tot.obj Z := totLift ε

lemma augmentation_app_app (r : SimplexCategoryᵒᵖ) (x : A.obj r) (n : SimplexCategory) :
    (((augmentation ε).app r x : cyl.obj r.unop ⟶ Z)).app n =
      fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ ε.app n := rfl

/-- The `n`th component `z_n : Δ[r] ⊗ Δ[n] ⟶ Z^n` of a totalization simplex, with its
type written out. -/
def zn {r : SimplexCategory} (z : cyl.obj r ⟶ Z) (n : ℕ) :
    SSet.stdSimplex.obj r ⊗ Δ[n] ⟶ Z.obj ⦋n⦌ := z.app ⦋n⦌

@[reassoc]
lemma zn_naturality {r : SimplexCategory} (z : cyl.obj r ⟶ Z) {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) :
    (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map α) ≫ zn z m = zn z n ≫ Z.map α :=
  z.naturality α

lemma zn_cyl_map {r r' : SimplexCategory} (z : cyl.obj r ⟶ Z) (g : r' ⟶ r) (n : ℕ) :
    zn (cyl.map g ≫ z) n = (SSet.stdSimplex.map g ▷ Δ[n]) ≫ zn z n := rfl

/-- The augmentation `a(x)` of an `r`-simplex `x`, as a map `cyl r ⟶ Z`. -/
def tl {r : SimplexCategory} (x : A.obj (op r)) : cyl.obj r ⟶ Z := (totLift ε).app (op r) x

lemma zn_totLift {r : SimplexCategory} (x : A.obj (op r)) (n : ℕ) :
    zn (tl ε x) n =
      fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ ε.app ⦋n⦌ := rfl

lemma zn_ext {r : SimplexCategory} {w w' : cyl.obj r ⟶ Z}
    (h : ∀ n : ℕ, zn w n = zn w' n) : w = w' :=
  NatTrans.ext (funext fun n => h n.len)

/-- The common data of a left or right splitting used to contract `Tot Z` onto `A`. -/
structure Core where
  /-- `q₀ : Z^0 ⟶ A`. -/
  q₀ : Z.obj ⦋0⦌ ⟶ A
  /-- `q n : Z^{n+1} ⟶ Z^n`. -/
  q : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌
  coaug_q₀ : coaug ε 0 ≫ q₀ = 𝟙 A
  /-- The ordinal shift `α ↦ α^±`. -/
  shift : ∀ {n m : ℕ}, (⦋n⦌ ⟶ ⦋m⦌) → (⦋n + 1⦌ ⟶ ⦋m + 1⦌)
  map_shift_q : ∀ {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌),
    Z.map (shift α) ≫ q m = q n ≫ Z.map α
  /-- `κ_n : Δ[1] ⊗ Δ[n] ⟶ Δ[n+1]`. -/
  κ : ∀ n : ℕ, Δ[1] ⊗ Δ[n] ⟶ Δ[n + 1]
  κ_shift : ∀ {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌),
    κ n ≫ SSet.stdSimplex.map (shift α) = (Δ[1] ◁ SSet.stdSimplex.map α) ≫ κ m
  /-- The endpoint of `Δ[1]` at which the homotopy is the identity. -/
  eId : Fin 2
  /-- The other endpoint, where the homotopy is `p ≫ a`. -/
  eV : Fin 2
  /-- On the identity endpoint, `κ_n` is the coface `face n`. -/
  face : ∀ n : ℕ, ⦋n⦌ ⟶ ⦋n + 1⦌
  const_eId_κ : ∀ {X : SSet.{u}} {n : ℕ} (g : X ⟶ Δ[n]),
    lift (const (SSet.stdSimplex.obj₀Equiv.symm eId)) g ≫ κ n = g ≫ SSet.stdSimplex.map (face n)
  map_face_q : ∀ n : ℕ, Z.map (face n) ≫ q n = 𝟙 _
  /-- On the other endpoint, `κ_n` is constant at the vertex `vert n`. -/
  vert : ∀ n : ℕ, ⦋0⦌ ⟶ ⦋n + 1⦌
  const_eV_κ : ∀ {X : SSet.{u}} {n : ℕ} (g : X ⟶ Δ[n]),
    lift (const (SSet.stdSimplex.obj₀Equiv.symm eV)) g ≫ κ n =
      g ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ vert n)
  map_vert_q : ∀ n : ℕ, Z.map (vert n) ≫ q n = q₀ ≫ coaug ε n

namespace Core

variable {ε} (c : Core ε)

/-- `q_n u_{n+1} = u_n`. -/
@[reassoc]
lemma coaug_q (n : ℕ) : coaug ε (n + 1) ≫ c.q n = coaug ε n := by
  rw [← coaug_map ε (c.vert n), Category.assoc, c.map_vert_q, ← Category.assoc, c.coaug_q₀,
    Category.id_comp]

/-! ### The retraction -/

/-- `Δ[r] ⟶ Δ[r] ⊗ Δ[0]`, the inverse of the projection. -/
def sec (r : SimplexCategory) : SSet.stdSimplex.obj r ⟶ SSet.stdSimplex.obj r ⊗ Δ[0] :=
  lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)

@[reassoc (attr := simp)]
lemma sec_fst (r : SimplexCategory) : sec r ≫ fst _ _ = 𝟙 _ := lift_fst _ _

@[reassoc]
lemma sec_naturality {r r' : SimplexCategory} (g : r' ⟶ r) :
    sec r' ≫ (SSet.stdSimplex.map g ▷ Δ[0]) = SSet.stdSimplex.map g ≫ sec r := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [sec]
  · exact SSet.stdSimplex.ext₀

@[reassoc]
lemma fst_sec (r : SimplexCategory) (n : ℕ) :
    fst (SSet.stdSimplex.obj r) Δ[n] ≫ sec r =
      SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [sec]
  · exact SSet.stdSimplex.ext₀

/-- Naturality of the retraction formula. -/
lemma retraction_naturality_aux {r r' : SimplexCategory} (z : cyl.obj r ⟶ Z) (g : r' ⟶ r) :
    SSet.yonedaEquiv (sec r' ≫ zn (cyl.map g ≫ z) 0 ≫ c.q₀) =
      A.map g.op (SSet.yonedaEquiv (sec r ≫ zn z 0 ≫ c.q₀)) := by
  rw [SSet.yonedaEquiv_naturality, zn_cyl_map, Category.assoc, sec_naturality_assoc]

/-- The retraction `p : Tot Z ⟶ A`: evaluation at `n = 0` (through `Δ[r] ≅ Δ[r] ⊗ Δ[0]`)
followed by `q₀`. -/
def retraction : Tot.obj Z ⟶ A where
  app r := TypeCat.ofHom fun z =>
    SSet.yonedaEquiv (sec r.unop ≫ zn (z : cyl.obj r.unop ⟶ Z) 0 ≫ c.q₀)
  naturality r r' f := by
    ext z
    exact c.retraction_naturality_aux (z : cyl.obj r.unop ⟶ Z) f.unop

lemma retraction_app (r : SimplexCategoryᵒᵖ) (z : (Tot.obj Z).obj r) :
    c.retraction.app r z =
      SSet.yonedaEquiv (sec r.unop ≫ zn (z : cyl.obj r.unop ⟶ Z) 0 ≫ c.q₀) := rfl

lemma augmentation_retraction_aux {r : SimplexCategory} (x : A.obj (op r)) :
    SSet.yonedaEquiv (sec r ≫ zn (tl ε x) 0 ≫ c.q₀) = x := by
  rw [zn_totLift]
  simp only [Category.assoc]
  rw [c.coaug_q₀, Category.comp_id, sec_fst_assoc, Equiv.apply_symm_apply]

/-- `p ∘ a = 1`. -/
theorem augmentation_retraction : augmentation ε ≫ c.retraction = 𝟙 A := by
  ext r x
  exact c.augmentation_retraction_aux (r := r.unop) x

/-! ### The homotopy -/

/-- `(s, v) ↦ (s, κ_n(l s, v))`. -/
def Φ {r : SimplexCategory} (l : SSet.stdSimplex.obj r ⟶ Δ[1]) (n : ℕ) :
    SSet.stdSimplex.obj r ⊗ Δ[n] ⟶ SSet.stdSimplex.obj r ⊗ Δ[n + 1] :=
  lift (fst _ _) (lift (fst _ _ ≫ l) (snd _ _) ≫ c.κ n)

@[reassoc (attr := simp)]
lemma Φ_fst {r : SimplexCategory} (l : SSet.stdSimplex.obj r ⟶ Δ[1]) (n : ℕ) :
    c.Φ l n ≫ fst _ _ = fst _ _ := lift_fst _ _

@[reassoc]
lemma Φ_shift {r : SimplexCategory} (l : SSet.stdSimplex.obj r ⟶ Δ[1]) {n m : ℕ}
    (α : ⦋n⦌ ⟶ ⦋m⦌) :
    c.Φ l n ≫ (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (c.shift α)) =
      (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map α) ≫ c.Φ l m := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [Φ]
  · have h : (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map α) ≫ lift (fst _ _ ≫ l) (snd _ _) =
        lift (fst _ _ ≫ l) (snd _ _) ≫ (Δ[1] ◁ SSet.stdSimplex.map α) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simp only [Φ, Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
    rw [c.κ_shift, ← Category.assoc, ← h, Category.assoc]

@[reassoc]
lemma Φ_precomp {r r' : SimplexCategory} (k : SSet.stdSimplex.obj r' ⟶ SSet.stdSimplex.obj r)
    (l : SSet.stdSimplex.obj r ⟶ Δ[1]) (n : ℕ) :
    c.Φ (k ≫ l) n ≫ (k ▷ Δ[n + 1]) = (k ▷ Δ[n]) ≫ c.Φ l n := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [Φ]
  · have h : (k ▷ Δ[n]) ≫ lift (fst _ _ ≫ l) (snd _ _) = lift (fst _ _ ≫ k ≫ l) (snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simp only [Φ, Category.assoc, whiskerRight_snd, lift_snd]
    rw [← Category.assoc (k ▷ _), h]

lemma Φ_const_eId {r : SimplexCategory} (n : ℕ) :
    c.Φ (const (SSet.stdSimplex.obj₀Equiv.symm c.eId) : SSet.stdSimplex.obj r ⟶ Δ[1]) n =
      SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (c.face n) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [Φ]
  · simp only [Φ, lift_snd, whiskerLeft_snd, comp_const]
    exact c.const_eId_κ _

lemma Φ_const_eV {r : SimplexCategory} (n : ℕ) :
    c.Φ (const (SSet.stdSimplex.obj₀Equiv.symm c.eV) : SSet.stdSimplex.obj r ⟶ Δ[1]) n =
      SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ c.vert n) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [Φ]
  · simp only [Φ, lift_snd, whiskerLeft_snd, comp_const]
    exact c.const_eV_κ _

lemma family_naturality_aux {r : SimplexCategory} (z : cyl.obj r ⟶ Z)
    (l : SSet.stdSimplex.obj r ⟶ Δ[1]) {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) :
    (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map α) ≫ c.Φ l m ≫ zn z (m + 1) ≫ c.q m =
      (c.Φ l n ≫ zn z (n + 1) ≫ c.q n) ≫ Z.map α := by
  have hz := zn_naturality z (c.shift α)
  simp only [Category.assoc]
  rw [← c.map_shift_q, ← Category.assoc (zn z _), ← hz, Category.assoc, c.Φ_shift_assoc]

/-- The totalization family `H(z, l)`: `H_n(z, l) = Φ_n(l) ≫ z_{n+1} ≫ q_n`. -/
def family {r : SimplexCategory} (z : cyl.obj r ⟶ Z) (l : SSet.stdSimplex.obj r ⟶ Δ[1]) :
    cyl.obj r ⟶ Z where
  app n := c.Φ l n.len ≫ zn z (n.len + 1) ≫ c.q n.len
  naturality n m α := c.family_naturality_aux z l (n := n.len) (m := m.len) α

lemma family_app {r : SimplexCategory} (z : cyl.obj r ⟶ Z) (l : SSet.stdSimplex.obj r ⟶ Δ[1])
    (n : ℕ) : zn (c.family z l) n = c.Φ l n ≫ zn z (n + 1) ≫ c.q n := rfl

/-- Outer naturality of the family. -/
lemma family_precomp {r r' : SimplexCategory} (z : cyl.obj r ⟶ Z)
    (l : SSet.stdSimplex.obj r ⟶ Δ[1]) (g : r' ⟶ r) :
    c.family (cyl.map g ≫ z) (SSet.stdSimplex.map g ≫ l) = cyl.map g ≫ c.family z l := by
  refine zn_ext fun n => ?_
  rw [family_app, zn_cyl_map, zn_cyl_map, family_app]
  simp only [Category.assoc]
  rw [c.Φ_precomp_assoc]

/-- The homotopy `H : Tot Z ⊗ Δ[1] ⟶ Tot Z`. -/
def homotopyMap : Tot.obj Z ⊗ Δ[1] ⟶ Tot.obj Z where
  app r := TypeCat.ofHom fun x =>
    (c.family (x.1 : cyl.obj r.unop ⟶ Z) (SSet.yonedaEquiv.symm x.2) : cyl.obj r.unop ⟶ Z)
  naturality r r' f := by
    ext ⟨z, t⟩
    have ht : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f t) =
        SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm t :=
      (SSet.yonedaEquiv_symm_naturality_left f.unop t).symm
    exact (congrArg (c.family (cyl.map f.unop ≫ (z : cyl.obj r.unop ⟶ Z))) ht).trans
      (c.family_precomp (z : cyl.obj r.unop ⟶ Z) _ f.unop)

lemma homotopyMap_app (r : SimplexCategoryᵒᵖ) (z : (Tot.obj Z).obj r)
    (t : (Δ[1] : SSet.{u}).obj r) :
    c.homotopyMap.app r (z, t) =
      (c.family (z : cyl.obj r.unop ⟶ Z) (SSet.yonedaEquiv.symm t) : cyl.obj r.unop ⟶ Z) :=
  rfl

lemma yonedaEquiv_symm_const_app {X Y : SSet.{u}} (y : Y _⦋0⦌) (r : SimplexCategoryᵒᵖ)
    (x : X.obj r) :
    (SSet.yonedaEquiv.symm ((const y : X ⟶ Y).app r x) : SSet.stdSimplex.obj r.unop ⟶ Y) =
      const y := by
  change SSet.yonedaEquiv.symm (Y.map (r.unop.const ⦋0⦌ 0).op y) = const y
  rw [← SSet.yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_zero, comp_const]

/-- The inclusion of `X` at the endpoint `e` of `Δ[1]`. -/
abbrev ιAt {X : SSet.{u}} (e : Fin 2) : X ⟶ X ⊗ Δ[1] :=
  lift (𝟙 X) (const (SSet.stdSimplex.obj₀Equiv.symm e))

lemma family_const_eId {r : SimplexCategory} (z : cyl.obj r ⟶ Z) :
    c.family z (const (SSet.stdSimplex.obj₀Equiv.symm c.eId)) = z := by
  refine zn_ext fun n => ?_
  have hz := zn_naturality z (c.face n)
  rw [family_app, Φ_const_eId, ← Category.assoc, hz, Category.assoc, c.map_face_q,
    Category.comp_id]

lemma family_const_eV {r : SimplexCategory} (z : cyl.obj r ⟶ Z) :
    c.family z (const (SSet.stdSimplex.obj₀Equiv.symm c.eV)) =
      tl ε (SSet.yonedaEquiv (sec r ≫ zn z 0 ≫ c.q₀)) := by
  refine zn_ext fun n => ?_
  rw [family_app, zn_totLift, Equiv.symm_apply_apply, Φ_const_eV, Functor.map_comp,
    whiskerLeft_comp, Category.assoc, zn_naturality_assoc z (c.vert n), c.map_vert_q]
  simp only [Category.assoc]
  rw [fst_sec_assoc]

/-- At the identity endpoint `H` is the identity. -/
theorem ιAt_eId_homotopyMap : ιAt c.eId ≫ c.homotopyMap = 𝟙 _ := by
  ext r z : 4
  exact (congrArg (c.family (z : cyl.obj r.unop ⟶ Z))
    (yonedaEquiv_symm_const_app (X := Tot.obj Z) _ r z)).trans (c.family_const_eId _)

/-- At the other endpoint `H` is `p ≫ a`. -/
theorem ιAt_eV_homotopyMap : ιAt c.eV ≫ c.homotopyMap = c.retraction ≫ augmentation ε := by
  ext r z : 4
  exact (congrArg (c.family (z : cyl.obj r.unop ⟶ Z))
    (yonedaEquiv_symm_const_app (X := Tot.obj Z) _ r z)).trans (c.family_const_eV _)

lemma family_augmentation {r : SimplexCategory} (x : A.obj (op r))
    (l : SSet.stdSimplex.obj r ⟶ Δ[1]) :
    c.family (tl ε x) l = tl ε x := by
  refine zn_ext fun n => ?_
  rw [family_app, zn_totLift, zn_totLift]
  simp only [Category.assoc]
  rw [c.coaug_q, Φ_fst_assoc]

/-- `H` is constant on the image of `a`: `H(a x, t) = a x`. -/
theorem augmentation_whiskerRight_homotopyMap :
    (augmentation ε ▷ Δ[1]) ≫ c.homotopyMap = fst _ _ ≫ augmentation ε := by
  ext r ⟨x, t⟩ : 4
  exact c.family_augmentation (r := r.unop) x _

/-- The homotopy as a Mathlib `SSet.Homotopy` when the identity endpoint is `1`. -/
def homotopyOfOne (h1 : c.eId = 1) (h0 : c.eV = 0) :
    SSet.Homotopy (c.retraction ≫ augmentation ε) (𝟙 (Tot.obj Z)) where
  h := c.homotopyMap
  h₀ := by
    have := c.ιAt_eV_homotopyMap
    rw [h0] at this
    exact this
  h₁ := by
    have := c.ιAt_eId_homotopyMap
    rw [h1] at this
    exact this
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- The homotopy as a Mathlib `SSet.Homotopy` when the identity endpoint is `0`. -/
def homotopyOfZero (h0 : c.eId = 0) (h1 : c.eV = 1) :
    SSet.Homotopy (𝟙 (Tot.obj Z)) (c.retraction ≫ augmentation ε) where
  h := c.homotopyMap
  h₀ := by
    have := c.ιAt_eId_homotopyMap
    rw [h0] at this
    exact this
  h₁ := by
    have := c.ιAt_eV_homotopyMap
    rw [h1] at this
    exact this
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

end Core

end StableAdams.ArithmeticFractureSquare.SplitAugmentedTot
