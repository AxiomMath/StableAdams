module

public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelModule
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.HomologyIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homology and homotopy of the `HZ` levels

For an abelian group `M` and the level module `G_n = levelModule M n` (the actual simplicial abelian group
structure on `(gammaSpace M).nablaLevel n`):

* **`isZero_homology_level`**: `H_j(alt G_n) = 0` for `j ≠ n`, by induction on `n` (base: `G_0` is constant;
  step: `susHomologyIso`, `isZero_homology_zero_succ`); the same for the normalized Moore complex
  (`isZero_moore_homology_level`);
* **`subsingleton_pi_level_of_lt`**: `π_j(|∇(HM)(n)|, ∗) = 0` for every `j > n`, by the Moore
  description `homotopyEquiv` of the homotopy sets of a simplicial module, the Milnor unit
  (`KanQuillen.Milnor.bijective_mapπ_unit`) and the singular–cubical comparison
  (`SingularCube.singularCubicalEquiv`), at the realized base vertex (`realBase_eq_vertex`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.GammaConnectivity

variable (M : Type) [AddCommGroup M]

/-- **The Moore complex of the constant level `G_0` vanishes in positive degrees.** -/
theorem isZero_moore_level_zero (k : ℕ) : IsZero ((moore (levelModule M 0)).X (k + 1)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have key : ∀ z : (moore (levelModule M 0)).X (k + 1), mooreIncl _ (k + 1) z = 0 := fun z => by
    have h := mooreIncl_face _ k z (Fin.last k)
    have hid : (levelModule M 0).δ (Fin.last k).succ = 𝟙 _ := (vecModule M).map_id _
    rw [hid] at h
    exact h
  exact ⟨fun z z' => mooreIncl_injective _ _ (by rw [key z, key z'])⟩

/-- The Moore inclusion as a homotopy equivalence. -/
abbrev mooreHE (G : SimplicialObject (ModuleCat.{0} ℤ)) :
    HomotopyEquiv (moore G) ((alternatingFaceMapComplex _).obj G) :=
  DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := G)

/-- **`H_j(alt G_n) = 0` for `j ≠ n`.** -/
theorem isZero_homology_level (n : ℕ) : ∀ j : ℕ, j ≠ n →
    IsZero (((alternatingFaceMapComplex _).obj (levelModule M n)).homology j) := by
  induction n with
  | zero =>
    rintro (_ | k) h
    · exact absurd rfl h
    · refine IsZero.of_iso ?_ ((mooreHE (levelModule M 0)).toHomologyIso (k + 1)).symm
      rw [← exactAt_iff_isZero_homology]
      exact ExactAt.of_isZero (isZero_moore_level_zero M k)
  | succ n ih =>
    rintro (_ | k) h
    · exact isZero_homology_zero_succ M n
    · exact (ih k (by omega)).of_iso (susHomologyIso M n k)

/-- **`H_j(N G_n) = 0` for `j ≠ n`** (normalized Moore complex). -/
theorem isZero_moore_homology_level (n j : ℕ) (h : j ≠ n) : IsZero ((moore (levelModule M n)).homology j) :=
  (isZero_homology_level M n j h).of_iso ((mooreHE (levelModule M n)).toHomologyIso j)

/-! ### Transport to the realized levels -/

open RealizationPiZero in
/-- The realized base point is the realization of the base vertex. -/
theorem realBase_eq_vertex (X : PtSSet.{0}) :
    PtSSet.realBase X = vertex (K := PtSSet.toSSet.obj X) (X.obj (op ⦋0⦌)).point := by
  let v₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have hsub : ∀ a b : |(Δ[0] : SSet.{0})|, a = b := fun a b => by
    obtain ⟨a', rfl⟩ := (stdSimplexHomeo 0).surjective a
    obtain ⟨b', rfl⟩ := (stdSimplexHomeo 0).surjective b
    rw [Subsingleton.elim a' b']
  have h1 : (PtSSet.basepoint X).app _ v₀ = (X.obj (op ⦋0⦌)).point := rfl
  rw [← h1, vertex_naturality]
  unfold PtSSet.realBase
  rw [hsub (stdSimplexHomeo 0 default) (vertex v₀)]

theorem unit_vertex_eq (K : SSet.{0}) (x : K _⦋0⦌) :
    (sSetTopAdj.unit.app K).app _ x = SingularCube.y0 (RealizationPiZero.vertex x) :=
  (Equiv.symm_apply_apply TopCat.toSSetObj₀Equiv _).symm

/-- The realized level `|∇(HM)(n)|`. -/
abbrev realLevel (n : ℕ) : TopCat.{0} := SSet.toTop.obj (PtSSet.toSSet.obj ((gammaSpace M).nablaLevel n))

instance kanComplex_level (n : ℕ) : SSet.KanComplex (PtSSet.toSSet.obj ((gammaSpace M).nablaLevel n)) :=
  kanComplex_U (levelModule M n)

/-- **Simplicial-to-topological transport at a vertex**: the Milnor unit, then the singular–cubical comparison. -/
def vertexPiEquiv (K : SSet.{0}) [SSet.KanComplex K] (x : K _⦋0⦌) (j : ℕ) :
    KanCx.π K j x ≃ HomotopyGroup (Fin j) (SSet.toTop.obj K) (RealizationPiZero.vertex x) := by
  have e := SingularCube.singularCubicalEquiv (T := SSet.toTop.obj K) (t := RealizationPiZero.vertex x) (n := j)
  rw [← unit_vertex_eq] at e
  exact (Equiv.ofBijective _ (KanQuillen.Milnor.bijective_mapπ_unit j K x)).trans e

/-- **Simplicial-to-topological transport at the base point of the realized level.** -/
def levelPiEquiv (n j : ℕ) :
    KanCx.π (U (levelModule M n)) j (zeroV (levelModule M n)) ≃
      HomotopyGroup (Fin j) (realLevel M n) (PtSSet.realBase ((gammaSpace M).nablaLevel n)) := by
  have e := vertexPiEquiv (PtSSet.toSSet.obj ((gammaSpace M).nablaLevel n))
    (((gammaSpace M).nablaLevel n).obj (op ⦋0⦌)).point j
  rw [← realBase_eq_vertex] at e
  exact e

/-- **`π_j(|∇(HM)(n)|, ∗) = 0` for `j > n`.** -/
theorem subsingleton_pi_level_of_lt (n j : ℕ) (h : n < j) :
    Subsingleton (HomotopyGroup (Fin j) (realLevel M n) (PtSSet.realBase ((gammaSpace M).nablaLevel n))) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hz : Subsingleton ((moore (levelModule M n)).homology (k + 1)) :=
    ModuleCat.subsingleton_of_isZero (isZero_moore_homology_level M n (k + 1) (by omega))
  have : Subsingleton (KanCx.π (U (levelModule M n)) (k + 1) (zeroV (levelModule M n))) :=
    (homotopyEquiv (levelModule M n) k).injective.subsingleton
  exact (levelPiEquiv M n (k + 1)).symm.injective.subsingleton

end StableAdams.ConnectiveComplexKTheory.HZ
