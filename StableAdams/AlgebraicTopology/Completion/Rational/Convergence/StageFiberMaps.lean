module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Split
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.WeakEquivalence
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.FirstStagePathPullback
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.DualDoldKanProjection
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two maps of the linear fibre square of `Tot_{s+1} ⟶ Tot_s`

For a cosimplicial simplicial set `Z` with a linear structure `L`, `N^{s+1} = normS L s` and
`π = normProj L s : M^{s+1} ⟶ N^{s+1}`:

* `normProj_dL_all`: `π ∘ d^i = 0` for every positive coface, at every level (including `s = 0`);
* `normProj_einv_δ`: the same through the identification `L.e : U M^{s+1} ≅ Z^{s+1}`;
* **`top_face_vanish`**: for `z ∈ Tot_{s+1} Z`, the family `π ∘ z_{s+1} : Δ[r] ⊗ Δ[s+1] ⟶ U N^{s+1}`
  vanishes on the faces `1, …, s+1` of `Δ[s+1]` (the horn `Λ^{s+1}_0`);
* **`bottom_face_vanish`**: for `z ∈ Tot_{s+1} Z`, the family
  `π ∘ d⁰ ∘ z_{s+1} : Δ[r] ⊗ Δ[s+1] ⟶ U N^{s+2}` (one level up) vanishes on every face of `Δ[s+1]`;
* **`eq_of_normProj_eq_of_sL_eq`**: an element of `M^{s+1}` is determined by its projection to
  `N^{s+1}` and its codegeneracies (the normal form `M^{s+1} = N^{s+1} ⊕ ker π`, with the
  codegeneracies injective on `ker π`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness.Assembly
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable {R : Type u} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)

/-- `π ∘ d^i = 0` for `1 ≤ i ≤ m + 1`, at every level `m`. -/
theorem normProj_dL_all (m : ℕ) (p : SimplexCategoryᵒᵖ) (i : ℕ) (hi0 : 0 < i) (hi : i < m + 2)
    (y : (L.M m).obj p) : ((normProj L m).app p).hom (L.dL m i hi hi0 p y) = 0 := by
  rcases m with _ | k
  · obtain rfl : i = 1 := by omega
    apply Subtype.ext
    change projAux L 0 p 1 (L.dL 0 1 hi hi0 p y) = 0
    rw [projAux_succ L 0 p 0 (by omega), projAux_zero, LinearMap.id_apply,
      L.sL_dL_self 0 0 (by omega), sub_self]
  · exact normProj_dL L k p i hi0 hi y

/-- `π ∘ (L.e)⁻¹ ∘ δ_i = 0` for every positive coface `δ_i : Z^m ⟶ Z^{m+1}`. -/
theorem normProj_einv_δ (m : ℕ) (i : Fin (m + 2)) (hi : i ≠ 0) (p : SimplexCategoryᵒᵖ)
    (x : (Z.obj ⦋m⦌).obj p) :
    ((normProj L m).app p).hom ((L.e (m + 1)).inv.app p ((Z.δ i).app p x)) = 0 := by
  have hi0 : 0 < (i : ℕ) := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exact absurd (Fin.ext h) hi
    · exact h
  have he : (L.e (m + 1)).inv.app p ((Z.δ i).app p x) =
      L.dL m i i.isLt hi0 p ((L.e m).inv.app p x) := by
    apply L.E_injective
    rw [L.E_dL, E_einv, E_einv]
  rw [he]
  exact normProj_dL_all L m p i hi0 i.isLt _

/-- The top family `π ∘ z_{s+1}` of an `r`-simplex of `Tot_{s+1} Z`. -/
abbrev topFam {r : SimplexCategory} {s : ℕ}
    (z : (degLE (s + 1)).ι ⋙ cyl.obj r ⟶ (degLE (s + 1)).ι ⋙ Z) :
    SSet.stdSimplex.obj r ⊗ Δ[s + 1] ⟶ UM (normS L s) :=
  znS z (s + 1) le_rfl ≫ (L.e (s + 1)).inv ≫ Umap (normProj L s)

/-- **The top family vanishes on the faces `1, …, s+1`.** -/
theorem top_face_vanish {r : SimplexCategory} {s : ℕ}
    (z : (degLE (s + 1)).ι ⋙ cyl.obj r ⟶ (degLE (s + 1)).ι ⋙ Z) (i : Fin (s + 2)) (hi : i ≠ 0)
    (p : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj r ⊗ Δ[s]).obj p) :
    ((SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.δ i)) ≫ topFam L z).app p y
      = 0 := by
  have hn := znS_naturality z (n := s) (m := s + 1) (by omega) le_rfl (SimplexCategory.δ i)
  change ((normProj L s).app p).hom ((L.e (s + 1)).inv.app p
    (((SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.δ i)) ≫
      znS z (s + 1) le_rfl).app p y)) = 0
  rw [hn]
  exact normProj_einv_δ L s i hi p _

/-- The bottom family `π ∘ d⁰ ∘ z_{s+1}` (with values in `N^{s+2}`). -/
abbrev bottomFam {r : SimplexCategory} {s : ℕ}
    (z : (degLE (s + 1)).ι ⋙ cyl.obj r ⟶ (degLE (s + 1)).ι ⋙ Z) :
    SSet.stdSimplex.obj r ⊗ Δ[s + 1] ⟶ UM (normS L (s + 1)) :=
  znS z (s + 1) le_rfl ≫ Z.δ 0 ≫ (L.e (s + 2)).inv ≫ Umap (normProj L (s + 1))

/-- **The bottom family vanishes on every face of `Δ[s+1]`.** -/
theorem bottom_face_vanish {r : SimplexCategory} {s : ℕ}
    (z : (degLE (s + 1)).ι ⋙ cyl.obj r ⟶ (degLE (s + 1)).ι ⋙ Z) (j : Fin (s + 2))
    (p : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj r ⊗ Δ[s]).obj p) :
    ((SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.δ j)) ≫ bottomFam L z).app p y
      = 0 := by
  have hn := znS_naturality z (n := s) (m := s + 1) (by omega) le_rfl (SimplexCategory.δ j)
  have hδ : Z.δ j ≫ Z.δ (0 : Fin (s + 3)) = Z.δ 0 ≫ Z.δ j.succ :=
    (CosimplicialObject.δ_comp_δ (X := Z) (i := 0) (j := j) (Fin.zero_le _)).symm
  change ((normProj L (s + 1)).app p).hom ((L.e (s + 2)).inv.app p ((Z.δ 0).app p
    (((SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.δ j)) ≫
      znS z (s + 1) le_rfl).app p y))) = 0
  rw [hn]
  change ((normProj L (s + 1)).app p).hom ((L.e (s + 2)).inv.app p
    ((Z.δ j ≫ Z.δ (0 : Fin (s + 3))).app p ((znS z s (by omega)).app p y))) = 0
  rw [hδ]
  exact normProj_einv_δ L (s + 1) j.succ (Fin.succ_ne_zero j) p _

/-- **Normal form**: an element of `M^{m+1}` is determined by its projection to `N^{m+1}` and its
codegeneracies. -/
theorem eq_of_normProj_eq_of_sL_eq (m : ℕ) (p : SimplexCategoryᵒᵖ) (x y : (L.M (m + 1)).obj p)
    (hπ : ((normProj L m).app p).hom x = ((normProj L m).app p).hom y)
    (hs : ∀ j (hj : j < m + 1), L.sL m j hj p x = L.sL m j hj p y) : x = y := by
  have hmem : ∀ j (hj : j < m + 1), L.sL m j hj p (x - y) = 0 := fun j hj => by
    rw [map_sub, hs j hj, sub_self]
  have h1 := projAux_of_mem L m p (x - y) hmem (m + 1)
  have h2 : projAux L m p (m + 1) (x - y) = 0 := by
    rw [map_sub]
    have := congrArg Subtype.val hπ
    change projAux L m p (m + 1) x = projAux L m p (m + 1) y at this
    rw [this, sub_self]
  rw [h2] at h1
  exact (sub_eq_zero.1 h1.symm)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
