module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.IntervalCone
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Affine spaces, punctured affine spaces and coordinate products
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0})

/-- `A_n = 𝔸^n_B`. -/
noncomputable abbrev AffA (n : ℕ) : Scheme.{0} := 𝔸(Fin n; B)

/-- `U_n = ⋃_r D(x_r) ⊆ 𝔸^n_B`, the complement of the zero section. -/
noncomputable def puncturedOpens (n : ℕ) : (AffA B n).Opens :=
  ⨆ r : Fin n, (AffA B n).basicOpen (AffineSpace.coord B r)

/-- The punctured affine space as a scheme. -/
noncomputable abbrev AffU (n : ℕ) : Scheme.{0} := puncturedOpens B n

/-- Factorization criterion: a map
`T ⟶ 𝔸^n_B` factors through `U_n` exactly when the principal opens of its pulled-back
coordinates cover `T`. -/
theorem factors_through_punctured_iff {n : ℕ} {T : Scheme.{0}} (f : T ⟶ AffA B n) :
    (∃ g : T ⟶ AffU B n, g ≫ (puncturedOpens B n).ι = f) ↔
      ⨆ r : Fin n, T.basicOpen (f.appTop (AffineSpace.coord B r)) = ⊤ := by
  have key : Set.range f ⊆ (puncturedOpens B n : Set (AffA B n)) ↔
      ⨆ r : Fin n, T.basicOpen (f.appTop (AffineSpace.coord B r)) = ⊤ := by
    rw [eq_top_iff]
    constructor
    · intro h t _
      have : f t ∈ puncturedOpens B n := h ⟨t, rfl⟩
      rw [puncturedOpens, TopologicalSpace.Opens.mem_iSup] at this
      rw [TopologicalSpace.Opens.mem_iSup]
      obtain ⟨r, hr⟩ := this
      refine ⟨r, ?_⟩
      have := Scheme.preimage_basicOpen f (AffineSpace.coord B r)
      exact (SetLike.ext_iff.mp this t).mp hr
    · rintro h _ ⟨t, rfl⟩
      have ht : t ∈ ⨆ r : Fin n, T.basicOpen (f.appTop (AffineSpace.coord B r)) :=
        h (Set.mem_univ t)
      rw [TopologicalSpace.Opens.mem_iSup] at ht
      change f t ∈ puncturedOpens B n
      rw [puncturedOpens, TopologicalSpace.Opens.mem_iSup]
      obtain ⟨r, hr⟩ := ht
      refine ⟨r, ?_⟩
      have := Scheme.preimage_basicOpen f (AffineSpace.coord B r)
      exact (SetLike.ext_iff.mp this t).mpr hr
  rw [← key]
  constructor
  · rintro ⟨g, rfl⟩ _ ⟨t, rfl⟩
    exact (g t).2
  · intro h
    refine ⟨IsOpenImmersion.lift _ f (by rwa [Scheme.Opens.range_ι]), IsOpenImmersion.lift_fac _ _ _⟩

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0}) (i j : ℕ)

/-- The fiber product `A_i ×_B A_j`. -/
noncomputable abbrev AffProd : Scheme.{0} := pullback (AffA B i ↘ B) (AffA B j ↘ B)

/-- Coordinate concatenation `A_i ×_B A_j ⟶ A_{i+j}`. -/
noncomputable def concatHom : AffProd B i j ⟶ AffA B (i + j) :=
  AffineSpace.homOfVector (pullback.fst _ _ ≫ AffA B i ↘ B)
    (Fin.append (fun r => (pullback.fst _ _ : AffProd B i j ⟶ _).appTop (AffineSpace.coord B r))
      (fun r => (pullback.snd _ _ : AffProd B i j ⟶ _).appTop (AffineSpace.coord B r)))

/-- The pair of coordinate-block projections `A_{i+j} ⟶ A_i ×_B A_j`. -/
noncomputable def splitHom : AffA B (i + j) ⟶ AffProd B i j :=
  pullback.lift (AffineSpace.reindex (Fin.castAdd j) B) (AffineSpace.reindex (Fin.natAdd i) B)
    (by rw [AffineSpace.reindex_over, AffineSpace.reindex_over])

lemma concatHom_appTop_coord (k : Fin (i + j)) :
    (concatHom B i j).appTop (AffineSpace.coord B k) =
      Fin.append (fun r => (pullback.fst _ _ : AffProd B i j ⟶ _).appTop (AffineSpace.coord B r))
        (fun r => (pullback.snd _ _ : AffProd B i j ⟶ _).appTop (AffineSpace.coord B r)) k :=
  AffineSpace.homOfVector_appTop_coord _ _ _

lemma splitHom_concatHom : splitHom B i j ≫ concatHom B i j = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, concatHom, AffineSpace.homOfVector_over, splitHom, pullback.lift_fst_assoc,
      AffineSpace.reindex_over, Category.id_comp]
  · intro k
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, concatHom_appTop_coord]
    refine Fin.addCases (fun r => ?_) (fun r => ?_) k
    · rw [Fin.append_left, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, splitHom,
        pullback.lift_fst, AffineSpace.reindex_appTop_coord]; rfl
    · rw [Fin.append_right, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, splitHom,
        pullback.lift_snd, AffineSpace.reindex_appTop_coord]; rfl

lemma concatHom_splitHom : concatHom B i j ≫ splitHom B i j = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, splitHom, pullback.lift_fst, Category.id_comp]
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.reindex_over, concatHom, AffineSpace.homOfVector_over]
    · intro r
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        concatHom_appTop_coord, Fin.append_left]
  · rw [Category.assoc, splitHom, pullback.lift_snd, Category.id_comp]
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.reindex_over, concatHom, AffineSpace.homOfVector_over,
        pullback.condition]
    · intro r
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        concatHom_appTop_coord, Fin.append_right]

/-- Concatenation: `A_i ×_B A_j ≅ A_{i+j}`. -/
noncomputable def concatIso : AffProd B i j ≅ AffA B (i + j) where
  hom := concatHom B i j
  inv := splitHom B i j
  hom_inv_id := concatHom_splitHom B i j
  inv_hom_id := splitHom_concatHom B i j

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0})

/-- `D^n = C(U_n ↪ A_n)` for `n > 0`. -/
noncomputable def sphereD (n : ℕ) : SimplicialObject Scheme.{0} :=
  intervalCone ((puncturedOpens B n).ι ≫ AffA B n ↘ B) (AffA B n ↘ B) (puncturedOpens B n).ι rfl

/-- `S = C(U_1 → B)`. -/
noncomputable def sphereS : SimplicialObject Scheme.{0} :=
  intervalCone ((puncturedOpens B 1).ι ≫ AffA B 1 ↘ B) (𝟙 B)
    ((puncturedOpens B 1).ι ≫ AffA B 1 ↘ B) (Category.comp_id _)

/-- The collapse `z : D^1 ⟶ S`: identity on the basepoint and mixed `U_1` summands and the
structure map `A_1 ⟶ B` on the constant-one summand. -/
noncomputable def sphereZ : sphereD B 1 ⟶ sphereS B :=
  coneHom _ _ _ _ _ _ _ _ (𝟙 _) (AffA B 1 ↘ B) (by simp) (by simp)

end StableAdams.AlgebraicPermutativeCategories
