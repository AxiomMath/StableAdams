module

public import StableAdams.AlgebraicGeometry.AffineSpace.CoordinateProduct
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The split torus `D(t_1 ⋯ t_n) ⊆ A_n` and monomial matrices
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

lemma range_subset_basicOpen_iff {T X : Scheme.{0}} (g : T ⟶ X) (r : Γ(X, ⊤)) :
    Set.range g ⊆ (X.basicOpen r : Set X) ↔ IsUnit (g.appTop r) := by
  rw [isUnit_iff_basicOpen_eq_top]
  have key := Scheme.preimage_basicOpen g r
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    exact (SetLike.ext_iff.mp key x).mp (h ⟨x, rfl⟩)
  · rintro h _ ⟨x, rfl⟩
    have hx : x ∈ T.basicOpen (g.appTop r) := by simp [h]
    exact (SetLike.ext_iff.mp key x).mpr hx

variable (B : Scheme.{0}) (n : ℕ)

/-- The torus `D(t_1 ⋯ t_n) ⊆ A_n`. -/
noncomputable def torOpens : (AffA B n).Opens :=
  (AffA B n).basicOpen (∏ j : Fin n, AffineSpace.coord B j)

/-- The structure map of the torus. -/
noncomputable def torStr : (torOpens B n : Scheme.{0}) ⟶ B := (torOpens B n).ι ≫ AffA B n ↘ B

/-- The torus over `B`. -/
noncomputable abbrev TorOver : Over B := Over.mk (torStr B n)

variable {B n}

lemma torPt_isUnit {T : Scheme.{0}} (g : T ⟶ AffA B n)
    (hg : Set.range g ⊆ (torOpens B n : Set (AffA B n))) (j : Fin n) :
    IsUnit (g.appTop (AffineSpace.coord B j)) := by
  have := (range_subset_basicOpen_iff g _).mp hg
  rw [map_prod] at this
  exact IsUnit.prod_univ_iff.mp this j

lemma range_comp_torι_subset {T : Scheme.{0}} (a : T ⟶ (torOpens B n : Scheme.{0})) :
    Set.range (a ≫ (torOpens B n).ι) ⊆ (torOpens B n : Set (AffA B n)) := by
  have : Set.range (a ≫ (torOpens B n).ι) ⊆ Set.range (torOpens B n).ι := by
    rintro _ ⟨x, rfl⟩; exact ⟨a x, rfl⟩
  rwa [Scheme.Opens.range_ι] at this

/-- `B`-points of the torus are vectors of units. -/
noncomputable def torEquiv (T : Over B) : (T ⟶ TorOver B n) ≃ (Fin n → Γ(T.left, ⊤)ˣ) where
  toFun φ j := (torPt_isUnit _ (range_comp_torι_subset φ.left) j).unit
  invFun v := Over.homMk
    (IsOpenImmersion.lift (torOpens B n).ι
      (AffineSpace.homOfVector T.hom fun j => (v j : Γ(T.left, ⊤))) (by
        rw [Scheme.Opens.range_ι, torOpens, range_subset_basicOpen_iff, map_prod]
        simp only [AffineSpace.homOfVector_appTop_coord]
        exact IsUnit.prod_univ_iff.mpr fun j => (v j).isUnit))
    (by
      change _ ≫ torStr B n = _
      rw [torStr, ← Category.assoc, IsOpenImmersion.lift_fac, AffineSpace.homOfVector_over])
  left_inv φ := by
    ext1
    rw [← cancel_mono (torOpens B n).ι]
    simp only [Over.homMk_left, IsOpenImmersion.lift_fac]
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, Category.assoc]
      have := Over.w φ
      simp only [TorOver, Over.mk_hom, torStr] at this
      exact this.symm
    · intro k
      rw [AffineSpace.homOfVector_appTop_coord]
      rfl
  right_inv v := by
    funext j
    apply Units.ext
    change (IsOpenImmersion.lift _ _ _ ≫ (torOpens B n).ι).appTop _ = _
    rw [IsOpenImmersion.lift_fac, AffineSpace.homOfVector_appTop_coord]

lemma torEquiv_val {T : Over B} (φ : T ⟶ TorOver B n) (j : Fin n) :
    (torEquiv T φ j : Γ(T.left, ⊤)) = (φ.left ≫ (torOpens B n).ι).appTop (AffineSpace.coord B j) :=
  rfl

lemma torEquiv_comp {T T' : Over B} (f : T' ⟶ T) (φ : T ⟶ TorOver B n) :
    torEquiv T' (f ≫ φ) = fun j => Units.map f.left.appTop.hom.toMonoidHom (torEquiv T φ j) := by
  funext j
  apply Units.ext
  rw [torEquiv_val, Over.comp_left, Category.assoc, Scheme.Hom.comp_appTop]
  rfl

end StableAdams.AlgebraicPermutativeCategories
