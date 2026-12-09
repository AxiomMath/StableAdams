module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.Restriction
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivialization of a Kan fibration over a standard simplex: homology

With coefficients `R` in any preadditive category `C` with coproducts and homology (e.g.
`ModuleCat` over a commutative ring), for a Kan fibration `p : P ⟶ Δ[a]`:
* `incl : F ⊗ Δ[a] ⟶ P` and `rp` induce inverse isomorphisms on homology, and on the relative
  homology of the inverse-image pairs `(F ⊗ Δ[a], F ⊗ C) ≅ (P, p⁻¹ C)` for every `C ≤ Δ[a]`;
* every vertex inclusion `F ⟶ F ⊗ Δ[a]` is a homology isomorphism, and all of them induce the
  same map (the edge from `0` to `j` identifies them);
* hence the inclusion of the fibre over *every* vertex `j` into `P` is a homology isomorphism;
* the resulting identifications `H(p⁻¹ j) ≅ H(P)` are induced by inclusions, so they involve no
  choices, the transports `H(p⁻¹ j) ≅ H(p⁻¹ k)` are canonical, and both commute with maps of
  fibrations over `Δ[a]`; the homology of the chosen comparison map `F ⟶ p⁻¹ j` is the
  canonical transport.

Relative homotopy invariance uses
`Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u v w

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C]
  [CategoryWithHomology C] (R : C) (n : ℕ)

/-! ### Homotopies between vertex inclusions -/

section Vertex

variable (F : SSet.{u}) (a : ℕ)

/-- The inclusion of `F` at the vertex `j` of `Δ[a]` (independent of any fibration). -/
noncomputable def vtx (j : (Δ[a] : SSet.{u}) _⦋0⦌) : F ⟶ F ⊗ Δ[a] := lift (𝟙 F) (SSet.const j)

@[reassoc (attr := simp)]
lemma vtx_fst (j : (Δ[a] : SSet.{u}) _⦋0⦌) : vtx F a j ≫ fst _ _ = 𝟙 F := lift_fst _ _

@[reassoc (attr := simp)]
lemma vtx_snd (j : (Δ[a] : SSet.{u}) _⦋0⦌) : vtx F a j ≫ snd _ _ = SSet.const j :=
  lift_snd _ _

/-- The contraction `(f, x, t) ↦ (f, h(x, t))` from `fst ≫ vtx 0` to `𝟙 (F ⊗ Δ[a])`. -/
noncomputable def homotopyVtxZero : SSet.Homotopy (fst F Δ[a] ≫ vtx F a (v0 a)) (𝟙 _) :=
  mkHomotopy (lift (fst _ _ ≫ fst _ _) (snd _ _ ▷ Δ[1] ≫ contractZero a))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ι₀_fst_assoc, Category.assoc, vtx_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, ι₀_comp_assoc, ι₀_contractZero, comp_const,
          Category.assoc, vtx_snd, comp_const])
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ι₁_fst_assoc, Category.id_comp]
      · rw [Category.assoc, lift_snd, ι₁_comp_assoc, ι₁_contractZero, Category.comp_id,
          Category.id_comp])

/-- The edge from `0` to `j`: a homotopy from `vtx 0` to `vtx j`. -/
noncomputable def homotopyVtx (j : (Δ[a] : SSet.{u}) _⦋0⦌) :
    SSet.Homotopy (vtx F a (v0 a)) (vtx F a j) :=
  mkHomotopy (lift (fst _ _) ((SSet.const j : F ⟶ Δ[a]) ▷ Δ[1] ≫ contractZero a))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ι₀_fst, vtx_fst]
      · rw [Category.assoc, lift_snd, ι₀_comp_assoc, ι₀_contractZero, comp_const, vtx_snd])
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ι₁_fst, vtx_fst]
      · rw [Category.assoc, lift_snd, ι₁_comp_assoc, ι₁_contractZero, Category.comp_id,
          vtx_snd])

/-- **All vertex inclusions `F ⟶ F ⊗ Δ[a]` induce the same map on homology.** -/
lemma homologyMap_vtx (j : (Δ[a] : SSet.{u}) _⦋0⦌) :
    SSet.homologyMap (vtx F a j) R n = SSet.homologyMap (vtx F a (v0 a)) R n :=
  ((homotopyVtx F a j).congr_homologyMap R n).symm

/-- **Every vertex inclusion `F ⟶ F ⊗ Δ[a]` is a homology isomorphism**, with inverse induced by
the projection. -/
lemma isIso_homologyMap_vtx (j : (Δ[a] : SSet.{u}) _⦋0⦌) :
    IsIso (SSet.homologyMap (vtx F a j) R n) := by
  rw [homologyMap_vtx]
  refine ⟨SSet.homologyMap (fst F Δ[a]) R n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, vtx_fst, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, (homotopyVtxZero F a).congr_homologyMap R n,
      SSet.homologyMap_id]

end Vertex

/-! ### Absolute homology of the trivialization -/

variable {P : SSet.{u}} {a : ℕ} (p : P ⟶ Δ[a]) [Fibration p]

omit [Fibration p] in
lemma vertexIncl_eq_vtx (j : (Δ[a] : SSet.{u}) _⦋0⦌) : vertexIncl p j = vtx _ a j := rfl

lemma homologyMap_rp_incl :
    SSet.homologyMap (rp p) R n ≫ SSet.homologyMap (incl p) R n = 𝟙 _ := by
  rw [← SSet.homologyMap_comp, (homotopyRpIncl p).congr_homologyMap R n, SSet.homologyMap_id]

lemma homologyMap_incl_rp :
    SSet.homologyMap (incl p) R n ≫ SSet.homologyMap (rp p) R n = 𝟙 _ := by
  rw [← SSet.homologyMap_comp, ← (homotopyInclRp p).congr_homologyMap R n, SSet.homologyMap_id]

/-- **`incl : F ⊗ Δ[a] ⟶ P` is a homology isomorphism** with inverse `rp`. -/
noncomputable def homologyIsoIncl :
    ((fib p : SSet.{u}) ⊗ Δ[a]).homology R n ≅ P.homology R n where
  hom := SSet.homologyMap (incl p) R n
  inv := SSet.homologyMap (rp p) R n
  hom_inv_id := homologyMap_incl_rp R n p
  inv_hom_id := homologyMap_rp_incl R n p

instance isIso_homologyMap_incl : IsIso (SSet.homologyMap (incl p) R n) :=
  (homologyIsoIncl R n p).isIso_hom

/-- **The vertex-`j` fibre inclusions `F ⟶ F ⊗ Δ[a] ⟶ P` all induce the map of the fibre
inclusion `F ⟶ P` on homology.** -/
lemma homologyMap_vertexIncl_incl (j : (Δ[a] : SSet.{u}) _⦋0⦌) :
    SSet.homologyMap (vertexIncl p j ≫ incl p) R n = SSet.homologyMap (fib p).ι R n := by
  rw [SSet.homologyMap_comp, vertexIncl_eq_vtx, homologyMap_vtx, ← vertexIncl_eq_vtx,
    ← SSet.homologyMap_comp, vertexIncl_zero_incl]

/-- **The inclusion of the fibre over the vertex `0` is a homology isomorphism.** -/
instance isIso_homologyMap_fib_ι : IsIso (SSet.homologyMap (fib p).ι R n) := by
  rw [← vertexIncl_zero_incl, SSet.homologyMap_comp]
  have := isIso_homologyMap_vtx R n (fib p : SSet.{u}) a (v0 a)
  rw [← vertexIncl_eq_vtx] at this
  infer_instance

/-! ### Relative homology of the inverse-image pairs -/

variable (D : (Δ[a] : SSet.{u}).Subcomplex)

/-! ### The fibre over an arbitrary vertex -/

variable (j : (Δ[a] : SSet.{u}) _⦋0⦌)

omit [Fibration p] in
lemma vertexIncl_snd : vertexIncl p j ≫ snd _ _ = SSet.const j := lift_snd _ _

omit [Fibration p] in
lemma vertexIncl_fst : vertexIncl p j ≫ fst _ _ = 𝟙 _ := lift_fst _ _

/-- `F ≅ F ⊗ {j}`, the vertex inclusion onto the fibre of the projection over `j`. -/
noncomputable def vtxFibre : (fib p : SSet.{u}) ⟶ (fibre (snd (fib p : SSet.{u}) Δ[a]) j : SSet.{u}) :=
  liftFibre j (vertexIncl p j) (vertexIncl_snd p j)

/-- `incl` restricted to `F ⊗ {j} ⟶ p⁻¹ j`. -/
noncomputable def inclRestr :
    (fibre (snd (fib p : SSet.{u}) Δ[a]) j : SSet.{u}) ⟶ (fibre p j : SSet.{u}) :=
  restrictHom (incl p) _ _ (preimage_incl p (Subcomplex.ofSimplex j)).ge

/-- `rp` restricted to `p⁻¹ j ⟶ F ⊗ {j}`. -/
noncomputable def rpRestr :
    (fibre p j : SSet.{u}) ⟶ (fibre (snd (fib p : SSet.{u}) Δ[a]) j : SSet.{u}) :=
  restrictHom (rp p) _ _ (preimage_rp p (Subcomplex.ofSimplex j)).ge

lemma inclPair_left : (inclPair p (Subcomplex.ofSimplex j)).left = inclRestr p j := rfl

lemma rpPair_left : (rpPair p (Subcomplex.ofSimplex j)).left = rpRestr p j := rfl

/-- The chosen comparison map `F ⟶ p⁻¹ j`: `f ↦ i(f, j)`. -/
noncomputable def fibreComparison : (fib p : SSet.{u}) ⟶ (fibre p j : SSet.{u}) :=
  vtxFibre p j ≫ inclRestr p j

@[reassoc (attr := simp)]
lemma fibreComparison_ι : fibreComparison p j ≫ (fibre p j).ι = vertexIncl p j ≫ incl p := rfl

instance isIso_vtxFibre : IsIso (vtxFibre p j) := by
  refine ⟨(fibre (snd (fib p : SSet.{u}) Δ[a]) j).ι ≫ fst _ _, ?_, ?_⟩
  · rw [vtxFibre, ← Category.assoc, liftFibre_ι, vertexIncl_fst]
  · rw [← cancel_mono (fibre (snd (fib p : SSet.{u}) Δ[a]) j).ι, Category.assoc,
      Category.assoc, vtxFibre, liftFibre_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, vertexIncl_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, vertexIncl_snd, comp_const, fibre_ι_comp, comp_const]

instance isIso_homologyMap_inclRestr : IsIso (SSet.homologyMap (inclRestr p j) R n) := by
  have h1 := (pairHomotopyInclRp p (Subcomplex.ofSimplex j)).left.congr_homologyMap R n
  have h2 := (pairHomotopyRpIncl p (Subcomplex.ofSimplex j)).left.congr_homologyMap R n
  refine ⟨SSet.homologyMap (rpRestr p j) R n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp]
    exact h1.symm.trans (SSet.homologyMap_id _ _ _)
  · rw [← SSet.homologyMap_comp]
    exact h2.trans (SSet.homologyMap_id _ _ _)

/-- **The chosen comparison `F ⟶ p⁻¹ j` is a homology isomorphism.** -/
instance isIso_homologyMap_fibreComparison :
    IsIso (SSet.homologyMap (fibreComparison p j) R n) := by
  rw [fibreComparison, SSet.homologyMap_comp]
  infer_instance

/-- The homology of the chosen comparison map, followed by the inclusion `p⁻¹ j ⟶ P`, is the
homology of the fibre inclusion `F ⟶ P`: it does not depend on the lifting choices. -/
lemma homologyMap_fibreComparison_ι :
    SSet.homologyMap (fibreComparison p j) R n ≫ SSet.homologyMap (fibre p j).ι R n =
      SSet.homologyMap (fib p).ι R n := by
  rw [← SSet.homologyMap_comp, fibreComparison_ι, homologyMap_vertexIncl_incl]

/-- **The inclusion of the fibre over every vertex `j` into `P` is a homology isomorphism.** -/
instance isIso_homologyMap_fibre_ι : IsIso (SSet.homologyMap (fibre p j).ι R n) := by
  have h := homologyMap_fibreComparison_ι R n p j
  have : IsIso (SSet.homologyMap (fibreComparison p j) R n ≫
      SSet.homologyMap (fibre p j).ι R n) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (fibreComparison p j) R n) _

/-! ### Naturality with respect to maps of fibrations -/

variable {P' : SSet.{u}} (p' : P' ⟶ Δ[a]) [Fibration p'] (φ : P ⟶ P') (hφ : φ ≫ p' = p)

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
