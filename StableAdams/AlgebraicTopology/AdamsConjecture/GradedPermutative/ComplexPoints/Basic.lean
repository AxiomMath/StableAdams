module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.GroupScheme
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of a graded algebraic permutative category over `ℂ`

For `P : GradedPermCat (Over SpecC)` the analytic points of `(Xⁱ)_s` and of `G_i` are the maps from
the unit object (`ptHomEquiv`). The degreewise point operations `actAn`, `tXAn`, `tGAn`, `sigAn`, `ptAn`
are the actual scheme maps on points, and every axiom of `P` gives the corresponding pointwise
equation (`T = 𝟙_`), with the rank casts as `▸`. The point simplicial spaces are
`anSO (P.X i) = P.X i ⋙ ptFunctor`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-- The analytic point simplicial space of a simplicial object over `ℂ`. -/
abbrev anSO (X : SimplicialObject (Over SpecC)) : SimplexCategoryᵒᵖ ⥤ TopCat.{0} := X ⋙ ptFunctor

namespace GradedPermCat

variable (P : GradedPermCat (Over SpecC))

/-- Degreewise analytic points of `Xⁱ`. -/
abbrev XP (i : ℕ) (s : SimplexCategoryᵒᵖ) : Type := Pt ((P.X i).obj s).hom

/-- Analytic points of `G_i`. -/
abbrev GP (i : ℕ) : Type := Pt (P.G i).hom

/-- Points are maps from the unit. -/
abbrev ptE (Y : Over SpecC) : Pt Y.hom ≃ (𝟙_ (Over SpecC) ⟶ Y) := ptHomEquiv Y

variable {P}

/-- The analytic action. -/
def actAn {i : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (g : P.GP i) : P.XP i s :=
  (ptE _).symm (lift (ptE _ x) (ptE _ g) ≫ (P.act i s).act)

/-- The analytic object tensor. -/
def tXAn {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) : P.XP (i + j) s :=
  (ptE _).symm (lift (ptE _ x) (ptE _ y) ≫ P.tX i j s)

/-- The analytic label tensor. -/
def tGAn {i j : ℕ} (g : P.GP i) (h : P.GP j) : P.GP (i + j) :=
  (ptE _).symm (lift (ptE _ g) (ptE _ h) ≫ P.tG i j)

/-- The analytic symmetry lift. -/
def sigAn {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) : P.GP (i + j) :=
  (ptE _).symm (lift (ptE _ x) (ptE _ y) ≫ P.sig i j s)

variable (P)

/-- The analytic basepoint. -/
def ptAn (i : ℕ) (s : SimplexCategoryᵒᵖ) : P.XP i s := (ptE _).symm (P.pt i s)

variable {P}

/-- The analytic operator. -/
def opAn {i : ℕ} {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : P.XP i s) : P.XP i s' :=
  (ptE _).symm (ptE _ x ≫ (P.X i).map α)

lemma anSO_map_apply {i : ℕ} {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : P.XP i s) :
    (anSO (P.X i)).map α x = opAn α x := rfl

/-! ### Basic point calculus -/

lemma ptE_symm_apply {Y : Over SpecC} (f : 𝟙_ (Over SpecC) ⟶ Y) : ptE Y ((ptE Y).symm f) = f :=
  (ptE Y).apply_symm_apply f

lemma ptE_mul {i : ℕ} (g h : P.GP i) : ptE _ (g * h) = ptE _ g * ptE _ h := ptHomEquiv_mul _ g h

lemma ptE_one {i : ℕ} : ptE _ (1 : P.GP i) = 1 := ptHomEquiv_one _

lemma toUnit_unit' : toUnit (𝟙_ (Over SpecC)) = 𝟙 _ := Subsingleton.elim _ _

lemma ptE_castX {i j : ℕ} (h : i = j) {s : SimplexCategoryᵒᵖ} (x : P.XP i s) :
    ptE _ (h ▸ x : P.XP j s) = ptE _ x ≫ eqToHom (congrArg (fun r => (P.X r).obj s) h) := by
  subst h; simp

lemma ptE_castG {i j : ℕ} (h : i = j) (g : P.GP i) :
    ptE _ (h ▸ g : P.GP j) = ptE _ g ≫ eqToHom (congrArg P.G h) := by
  subst h; simp

/-! ### Pointwise axioms -/

theorem actAn_one {i : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) : actAn x 1 = x := by
  apply (ptE _).injective
  rw [actAn, ptE_symm_apply, ptE_one]
  exact (P.act i s).act_one _

theorem actAn_mul {i : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (g h : P.GP i) :
    actAn x (g * h) = actAn (actAn x g) h := by
  apply (ptE _).injective
  rw [actAn, actAn, actAn, ptE_symm_apply, ptE_symm_apply, ptE_symm_apply, ptE_mul]
  exact ((P.act i s).act_mul _ _ _).symm

theorem tGAn_one (i j : ℕ) : tGAn (1 : P.GP i) (1 : P.GP j) = 1 := by
  apply (ptE _).injective
  rw [tGAn, ptE_symm_apply, ptE_one, ptE_one, ptE_one]
  exact P.tG_one i j

theorem tGAn_mul {i j : ℕ} (g g' : P.GP i) (h h' : P.GP j) :
    tGAn (g * g') (h * h') = tGAn g h * tGAn g' h' := by
  apply (ptE _).injective
  rw [tGAn, ptE_symm_apply, ptE_mul, ptE_mul, ptE_mul, tGAn, tGAn, ptE_symm_apply, ptE_symm_apply]
  exact P.tG_mul i j _ _ _ _

theorem tXAn_act {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) (g : P.GP i) (h : P.GP j) :
    tXAn (actAn x g) (actAn y h) = actAn (tXAn x y) (tGAn g h) := by
  apply (ptE _).injective
  simp only [tXAn, actAn, tGAn, ptE_symm_apply]
  exact P.tX_act i j s _ _ _ _

theorem collapseA_left {i j : ℕ} {s : SimplexCategoryᵒᵖ} (hi : 0 < i) (hj : 0 < j) (y : P.XP j s) :
    tXAn (P.ptAn i s) y = P.ptAn (i + j) s := by
  apply (ptE _).injective
  simp only [tXAn, ptAn, ptE_symm_apply]
  have := P.collapse_left i j s hi hj (ptE _ y)
  rwa [toUnit_unit', Category.id_comp, Category.id_comp] at this

theorem collapseA_right {i j : ℕ} {s : SimplexCategoryᵒᵖ} (hi : 0 < i) (hj : 0 < j) (x : P.XP i s) :
    tXAn x (P.ptAn j s) = P.ptAn (i + j) s := by
  apply (ptE _).injective
  simp only [tXAn, ptAn, ptE_symm_apply]
  have := P.collapse_right i j s hi hj (ptE _ x)
  rwa [toUnit_unit', Category.id_comp, Category.id_comp] at this

theorem tXAn_unit_left {j : ℕ} {s : SimplexCategoryᵒᵖ} (u : P.XP 0 s) (y : P.XP j s) :
    tXAn u y = (Nat.zero_add j).symm ▸ y := by
  apply (ptE _).injective
  rw [tXAn, ptE_symm_apply, ptE_castX]
  exact P.tX_unit_left j s _ _

theorem tXAn_unit_right {i : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (u : P.XP 0 s) : tXAn x u = x := by
  apply (ptE _).injective
  rw [tXAn, ptE_symm_apply]
  exact P.tX_unit_right i s _ _

theorem tGAn_unit_left {j : ℕ} (u : P.GP 0) (h : P.GP j) : tGAn u h = (Nat.zero_add j).symm ▸ h := by
  apply (ptE _).injective
  rw [tGAn, ptE_symm_apply, ptE_castG]
  exact P.tG_unit_left j _ _

theorem tGAn_unit_right {i : ℕ} (g : P.GP i) (u : P.GP 0) : tGAn g u = g := by
  apply (ptE _).injective
  rw [tGAn, ptE_symm_apply]
  exact P.tG_unit_right i _ _

theorem tXAn_assoc {i j k : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) (z : P.XP k s) :
    (Nat.add_assoc i j k ▸ tXAn (tXAn x y) z : P.XP (i + (j + k)) s) = tXAn x (tXAn y z) := by
  apply (ptE _).injective
  rw [ptE_castX]
  simp only [tXAn, ptE_symm_apply, Category.assoc]
  exact P.tX_assoc i j k s _ _ _

theorem tGAn_assoc {i j k : ℕ} (g : P.GP i) (h : P.GP j) (l : P.GP k) :
    (Nat.add_assoc i j k ▸ tGAn (tGAn g h) l : P.GP (i + (j + k))) = tGAn g (tGAn h l) := by
  apply (ptE _).injective
  rw [ptE_castG]
  simp only [tGAn, ptE_symm_apply, Category.assoc]
  exact P.tG_assoc i j k _ _ _

theorem sigAn_tgt {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) :
    actAn (tXAn x y) (sigAn x y) = (Nat.add_comm j i ▸ tXAn y x : P.XP (i + j) s) := by
  apply (ptE _).injective
  rw [ptE_castX]
  simp only [tXAn, actAn, sigAn, ptE_symm_apply, Category.assoc]
  exact P.sig_tgt i j s _ _

theorem sigAn_natural {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) (g : P.GP i) (h : P.GP j) :
    tGAn g h * sigAn (actAn x g) (actAn y h) = sigAn x y * (Nat.add_comm j i ▸ tGAn h g : P.GP (i + j)) := by
  apply (ptE _).injective
  rw [ptE_mul, ptE_mul, ptE_castG]
  simp only [tGAn, actAn, sigAn, ptE_symm_apply, Category.assoc]
  exact P.sig_natural i j s _ _ _ _

theorem sigAn_unit_left {j : ℕ} {s : SimplexCategoryᵒᵖ} (u : P.XP 0 s) (y : P.XP j s) : sigAn u y = 1 := by
  apply (ptE _).injective
  rw [sigAn, ptE_symm_apply, ptE_one]
  exact P.sig_unit_left j s _ _

theorem sigAn_unit_right {i : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (u : P.XP 0 s) : sigAn x u = 1 := by
  apply (ptE _).injective
  rw [sigAn, ptE_symm_apply, ptE_one]
  exact P.sig_unit_right i s _ _

theorem sigAn_sig {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) :
    sigAn x y * (Nat.add_comm j i ▸ sigAn y x : P.GP (i + j)) = 1 := by
  apply (ptE _).injective
  rw [ptE_mul, ptE_castG, ptE_one]
  simp only [sigAn, ptE_symm_apply, Category.assoc]
  exact P.sig_sig i j s _ _

theorem hexagonA {i j k : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) (z : P.XP k s) :
    (Nat.add_assoc i j k ▸ sigAn (tXAn x y) z : P.GP (i + (j + k))) =
      tGAn 1 (sigAn y z) * (rankHex i j k ▸ tGAn (sigAn x z) 1 : P.GP (i + (j + k))) := by
  apply (ptE _).injective
  rw [ptE_castG, ptE_mul, ptE_castG]
  simp only [tGAn, tXAn, sigAn, ptE_symm_apply, Category.assoc, ptE_one]
  exact P.hexagon i j k s _ _ _

/-! ### Naturality in the simplicial degree -/

theorem opAn_ptAn {i : ℕ} {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') : opAn α (P.ptAn i s) = P.ptAn i s' := by
  apply (ptE _).injective
  rw [opAn, ptE_symm_apply, ptAn, ptAn, ptE_symm_apply, ptE_symm_apply]
  exact P.pt_natural i α

theorem opAn_actAn {i : ℕ} {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : P.XP i s) (g : P.GP i) :
    opAn α (actAn x g) = actAn (opAn α x) g := by
  apply (ptE _).injective
  simp only [opAn, actAn, ptE_symm_apply]
  exact (P.act_natural i α _ _).symm

theorem opAn_tXAn {i j : ℕ} {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : P.XP i s) (y : P.XP j s) :
    opAn α (tXAn x y) = tXAn (opAn α x) (opAn α y) := by
  apply (ptE _).injective
  simp only [opAn, tXAn, ptE_symm_apply]
  exact (P.tX_natural i j α _ _).symm

theorem sigAn_opAn {i j : ℕ} {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : P.XP i s) (y : P.XP j s) :
    sigAn (opAn α x) (opAn α y) = sigAn x y := by
  apply (ptE _).injective
  simp only [opAn, sigAn, ptE_symm_apply]
  exact P.sig_natural_simp i j α _ _

end GradedPermCat

end

end StableAdams.AlgebraicPermutativeCategories
