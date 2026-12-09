module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general linear group scheme `G_n = D(det) ⊆ 𝔸^{n²}_B`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

lemma isUnit_iff_basicOpen_eq_top {X : Scheme.{u}} (f : Γ(X, ⊤)) :
    IsUnit f ↔ X.basicOpen f = ⊤ := by
  refine ⟨X.basicOpen_of_isUnit, fun h => ?_⟩
  have hu := X.toRingedSpace.isUnit_res_basicOpen f
  have : f = X.presheaf.map (homOfLE h.ge).op
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rw [show (homOfLE (X.basicOpen_le f)).op ≫ (homOfLE h.ge).op = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  rw [this]
  exact hu.map _

variable (B : Scheme.{0}) (n : ℕ)

/-- The affine space `𝔸^{n×n}_B` of matrices. -/
noncomputable abbrev MatSp : Scheme.{0} := 𝔸(Fin n × Fin n; B)

/-- The universal matrix of coordinates. -/
noncomputable def univMat : Matrix (Fin n) (Fin n) Γ(MatSp B n, ⊤) :=
  fun i j => AffineSpace.coord B (i, j)

/-- `G_n = D(det) ⊆ 𝔸^{n²}_B`. -/
noncomputable def glOpens : (MatSp B n).Opens := (MatSp B n).basicOpen (univMat B n).det

/-- The structure map of `G_n`. -/
noncomputable def glStr : (glOpens B n : Scheme.{0}) ⟶ B := (glOpens B n).ι ≫ MatSp B n ↘ B

/-- `G_n` as an object over `B`. -/
noncomputable abbrev GLn : Over B := Over.mk (glStr B n)

variable {B n}

/-- The matrix of a `B`-point of `𝔸^{n×n}`. -/
noncomputable def matOf {T : Scheme.{0}} (g : T ⟶ MatSp B n) : Matrix (Fin n) (Fin n) Γ(T, ⊤) :=
  (univMat B n).map g.appTop.hom

lemma matOf_det {T : Scheme.{0}} (g : T ⟶ MatSp B n) :
    (matOf g).det = g.appTop (univMat B n).det :=
  (RingHom.map_det g.appTop.hom _).symm

lemma factors_iff_isUnit {T : Scheme.{0}} (g : T ⟶ MatSp B n) :
    Set.range g ⊆ (glOpens B n : Set (MatSp B n)) ↔ IsUnit (matOf g).det := by
  rw [matOf_det, isUnit_iff_basicOpen_eq_top]
  have key := Scheme.preimage_basicOpen g (univMat B n).det
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    exact (SetLike.ext_iff.mp key x).mp (h ⟨x, rfl⟩)
  · rintro h _ ⟨x, rfl⟩
    have hx : x ∈ T.basicOpen (g.appTop (univMat B n).det) := by simp [h]
    exact (SetLike.ext_iff.mp key x).mpr hx

lemma matOf_comp {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ MatSp B n) :
    matOf (f ≫ g) = (matOf g).map f.appTop.hom := by
  ext i j
  simp [matOf, Matrix.map_apply]
  rfl

lemma matOf_homOfVector {T : Scheme.{0}} (f : T ⟶ B) (v : Fin n × Fin n → Γ(T, ⊤)) :
    matOf (AffineSpace.homOfVector f v) = fun i j => v (i, j) := by
  ext i j
  simp [matOf, univMat, Matrix.map_apply]

/-- `B`-points of `G_n` with values in `T` are invertible matrices over `Γ(T)`. -/
noncomputable def glEquiv (T : Over B) :
    (T ⟶ GLn B n) ≃ GL (Fin n) Γ(T.left, ⊤) where
  toFun φ := Matrix.nonsingInvUnit (matOf (φ.left ≫ (glOpens B n).ι))
    ((factors_iff_isUnit _).mp (by
      have : Set.range (φ.left ≫ (glOpens B n).ι) ⊆ Set.range (glOpens B n).ι := by
        rintro _ ⟨x, rfl⟩; exact ⟨φ.left x, rfl⟩
      rwa [Scheme.Opens.range_ι] at this))
  invFun M := Over.homMk
    (IsOpenImmersion.lift (glOpens B n).ι
      (AffineSpace.homOfVector T.hom fun k => M.1 k.1 k.2) (by
        rw [Scheme.Opens.range_ι, factors_iff_isUnit, matOf_homOfVector]
        exact (Matrix.isUnits_det_units M)))
    (by
      change _ ≫ glStr B n = _
      rw [glStr, ← Category.assoc, IsOpenImmersion.lift_fac, AffineSpace.homOfVector_over])
  left_inv φ := by
    ext1
    rw [← cancel_mono (glOpens B n).ι]
    simp only [Over.homMk_left, IsOpenImmersion.lift_fac]
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, Category.assoc]
      have := Over.w φ
      simp only [GLn, Over.mk_hom, glStr] at this
      exact this.symm
    · intro k
      rw [AffineSpace.homOfVector_appTop_coord]
      rfl
  right_inv M := by
    apply Units.ext
    ext i j
    change matOf (IsOpenImmersion.lift _ _ _ ≫ (glOpens B n).ι) i j = _
    rw [IsOpenImmersion.lift_fac, matOf_homOfVector]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0}) (n : ℕ)

/-- The functor of points `T ↦ GL_n(Γ(T))` on `B`-schemes. -/
noncomputable def glFunctor : (Over B)ᵒᵖ ⥤ GrpCat.{0} where
  obj T := GrpCat.of (GL (Fin n) Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.unop.left.appTop.hom)
  map_id T := by
    ext M : 2
    apply Units.ext
    ext i j
    simp
  map_comp f g := by
    ext M : 2
    apply Units.ext
    ext i j
    simp
    rfl

/-- `G_n` represents `T ↦ GL_n(Γ(T))`. -/
noncomputable def glRepresentableBy : (glFunctor B n ⋙ forget _).RepresentableBy (GLn B n) where
  homEquiv := glEquiv _
  homEquiv_comp f g := by
    apply Units.ext
    ext i j
    change matOf ((f ≫ g).left ≫ (glOpens B n).ι) i j =
      f.left.appTop.hom (matOf (g.left ≫ (glOpens B n).ι) i j)
    rw [Over.comp_left, Category.assoc, matOf_comp]
    rfl

/-- `G_n = D(det)` is a group object over `B`
whose group law on `T`-points is matrix multiplication with unit the identity matrix and inverse
`det(g)⁻¹ adj(g)`. -/
noncomputable instance glGrpObj : GrpObj (GLn B n) :=
  GrpObj.ofRepresentableBy _ (glFunctor B n) (glRepresentableBy B n)

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {B : Scheme.{0}} {n : ℕ}

lemma glEquiv_comp {T T' : Over B} (f : T' ⟶ T) (g : T ⟶ GLn B n) :
    glEquiv T' (f ≫ g) = Matrix.GeneralLinearGroup.map f.left.appTop.hom (glEquiv T g) :=
  (glRepresentableBy B n).homEquiv_comp f g

lemma glEquiv_mul {T : Over B} (f g : T ⟶ GLn B n) :
    glEquiv T (lift f g ≫ μ) = glEquiv T f * glEquiv T g := by
  have hμ : (μ : GLn B n ⊗ GLn B n ⟶ GLn B n) =
      (glEquiv _).symm (glEquiv _ (fst _ _) * glEquiv _ (snd _ _)) := rfl
  rw [hμ, glEquiv_comp, Equiv.apply_symm_apply, map_mul, ← glEquiv_comp, ← glEquiv_comp,
    lift_fst, lift_snd]

lemma glEquiv_one {T : Over B} : glEquiv T (toUnit T ≫ (η : 𝟙_ (Over B) ⟶ GLn B n)) = 1 := by
  have hη : (η : 𝟙_ (Over B) ⟶ GLn B n) = (glEquiv _).symm 1 := rfl
  rw [hη, glEquiv_comp, Equiv.apply_symm_apply, map_one]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

lemma exists_isUnit_vecMul {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (v : Fin n → R)
    (M : GL (Fin n) R) (h : ∃ r, IsUnit (v r)) : ∃ j, IsUnit (Matrix.vecMul v M.1 j) := by
  by_contra hne
  push Not at hne
  obtain ⟨r, hr⟩ := h
  have hv : v = Matrix.vecMul (Matrix.vecMul v M.1) (M⁻¹).1 := by
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  rw [hv] at hr
  have hmem : Matrix.vecMul (Matrix.vecMul v M.1) (M⁻¹).1 r ∈ IsLocalRing.maximalIdeal R := by
    rw [Matrix.vecMul, dotProduct]
    exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr (hne j))
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem hr

lemma iSup_basicOpen_vecMul {T : Scheme.{0}} {n : ℕ} (v : Fin n → Γ(T, ⊤))
    (M : GL (Fin n) Γ(T, ⊤)) (h : ⨆ r, T.basicOpen (v r) = ⊤) :
    ⨆ j, T.basicOpen (Matrix.vecMul v M.1 j) = ⊤ := by
  rw [eq_top_iff]
  intro t _
  have ht : t ∈ ⨆ r, T.basicOpen (v r) := by simp [h]
  rw [TopologicalSpace.Opens.mem_iSup] at ht ⊢
  obtain ⟨r, hr⟩ := ht
  rw [Scheme.mem_basicOpen_top] at hr
  let φ := (T.presheaf.germ ⊤ t trivial).hom
  obtain ⟨j, hj⟩ := exists_isUnit_vecMul (φ ∘ v) (Matrix.GeneralLinearGroup.map φ M) ⟨r, hr⟩
  refine ⟨j, ?_⟩
  rw [Scheme.mem_basicOpen_top]
  change IsUnit (φ _)
  rw [RingHom.map_vecMul]
  exact hj

end StableAdams.AlgebraicPermutativeCategories
