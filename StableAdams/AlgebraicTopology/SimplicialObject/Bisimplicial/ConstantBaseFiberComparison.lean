module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SharpRowsConstantBase
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.VertexFiberCriterion
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.Augmentation
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict fibres of an augmented simplicial space over a base

Fix a simplicial space `Z : Δᵒᵖ ⥤ TopCat.{u}`, an actual augmentation `aug : Z ⟶ const T`, and `ρ : T ⟶ B`.
Write `zB n = aug_n ≫ ρ : Z_n ⟶ B`.

* `fibZ aug ρ b`: the strict fibre simplicial space `n ↦ (zB n)⁻¹ b`, with the subspace topology and the restricted
  operators. `fibAug aug ρ b : fibZ b ⟶ const (ρ⁻¹ b)` is the restricted augmentation, and `fibι` is the inclusion.
  When `Z` is CGWH and `B` is weak Hausdorff, `fibZ b` is CGWH (`isCGWHSimplicial_fibZ`): the fibres are closed.
* `rowπ aug ρ : R_b Z ⟶ const (R_b B)`, the rowwise singular maps of `zB`, and `diagπ (rowπ aug ρ)` its diagonal;
  `diagAug_over`: `diagAug aug ≫ R_b ρ = diagπ (rowπ aug ρ)`.
* `toFibD`, `isIso_toFibD`: for a vertex `y` of `R_b B` with underlying point `b`, the strict simplicial fibre of
  `diagπ` over `y` is `diag R_b (fibZ b)`. `toFibD_vfib`: under this and `SerreSingularTransport.toFibre` for `ρ`,
  the fibre map of `diagAug aug` over `y` is exactly `diagAug (fibAug aug ρ b)`.
* `rlp_J_rowπ`, `isSharp_diagπ`: when every `Z_n → B` is a Serre fibration, the rows
  `R_b Z_n ⟶ R_b B` are Kan fibrations, hence sharp, so the diagonal `diagπ (rowπ aug ρ)` is sharp
  (`isSharp_diag_of_rows`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.SerreSingularTransport

universe u

namespace StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T B : TopCat.{u}}
  (aug : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) (ρ : T ⟶ B)

/-- The composite `Z_n ⟶ T ⟶ B`. -/
abbrev zB (n : SimplexCategoryᵒᵖ) : Z.obj n ⟶ B := aug.app n ≫ ρ

theorem zB_naturality {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') : Z.map θ ≫ zB aug ρ n' = zB aug ρ n := by
  rw [← Category.assoc, aug.naturality]
  rfl

theorem zB_map_apply {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (x : Z.obj n) :
    zB aug ρ n' (Z.map θ x) = zB aug ρ n x :=
  ConcreteCategory.congr_hom (zB_naturality aug ρ θ) x

/-! ### The strict fibre simplicial space -/

/-- **The strict fibre simplicial space** `n ↦ (Z_n → B)⁻¹ b` with the subspace topology. -/
def fibZ (b : B) : SimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj n := fiberTop (zB aug ρ n) b
  map θ := TopCat.ofHom ⟨fun x => ⟨Z.map θ x.1, (zB_map_apply aug ρ θ x.1).trans x.2⟩,
    ((Z.map θ).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id n := by
    ext x
    exact ConcreteCategory.congr_hom (Z.map_id n) x.1
  map_comp θ θ' := by
    ext x
    exact ConcreteCategory.congr_hom (Z.map_comp θ θ') x.1

/-- The strict fibre of `T` over `b`. -/
abbrev fibT (b : B) : TopCat.{u} := fiberTop ρ b

/-- **The restricted augmentation** `Z_{•,b} ⟶ const T_b`. -/
def fibAug (b : B) : fibZ aug ρ b ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (fibT ρ b) where
  app n := TopCat.ofHom ⟨fun x => ⟨aug.app n x.1, x.2⟩,
    ((aug.app n).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  naturality n n' θ := by
    ext x
    exact Subtype.ext (aug_naturality_apply aug θ x.1)

/-- The inclusion `Z_{•,b} ⟶ Z`. -/
def fibι (b : B) : fibZ aug ρ b ⟶ Z where
  app n := fiberTopι (zB aug ρ n) b
  naturality _ _ _ := rfl

theorem fibι_aug (b : B) (n : SimplexCategoryᵒᵖ) :
    (fibι aug ρ b).app n ≫ aug.app n = (fibAug aug ρ b).app n ≫ fiberTopι ρ b := rfl

/-- **The strict fibres of a CGWH simplicial space over a weak Hausdorff base are CGWH.** -/
theorem isCGWHSimplicial_fibZ (hZ : IsCGWHSimplicial Z) (hB : WH B) (b : B) :
    IsCGWHSimplicial (fibZ aug ρ b) where
  cg n := by
    have := hZ.cg n
    have := hB.t1Space
    exact uCompactlyGeneratedSpace_of_isClosed_subtype
      ((isClosed_singleton (x := b)).preimage (zB aug ρ n).hom.continuous)
  wh n := (hZ.wh n).subtype _

/-! ### The rowwise singular maps -/

/-- The rowwise singular maps `R_b Z_n ⟶ R_b B`. -/
def rowπ : singBis Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.toSSet.obj B) where
  app n := TopCat.toSSet.map (zB aug ρ n)
  naturality n n' θ := by
    change TopCat.toSSet.map (Z.map θ) ≫ TopCat.toSSet.map (zB aug ρ n') = TopCat.toSSet.map (zB aug ρ n) ≫ 𝟙 _
    rw [← Functor.map_comp, zB_naturality, Category.comp_id]

/-- `diagAug aug` lies over `R_b B`. -/
theorem diagAug_over : diagAug aug ≫ TopCat.toSSet.map ρ = diagπ (rowπ aug ρ) := by
  ext n : 1
  change (TopCat.toSSet.map (aug.app n)).app n ≫ (TopCat.toSSet.map ρ).app n =
    (TopCat.toSSet.map (aug.app n ≫ ρ)).app n
  rw [← NatTrans.comp_app, ← Functor.map_comp]

/-- Every row is a Kan fibration when every `Z_n → B` is Serre. -/
theorem rlp_J_rowπ (hZq : ∀ n, StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (zB aug ρ n).hom) (n : SimplexCategoryᵒᵖ) :
    SSet.modelCategoryQuillen.J.{u}.rlp ((rowπ aug ρ).app n) :=
  (SSet.modelCategoryQuillen.fibration_iff _).1 (isKanFibration_toSSet_map _ (hZq n))

/-- **The diagonal of the singular rows is sharp.** -/
theorem isSharp_diagπ (hZq : ∀ n, StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (zB aug ρ n).hom) :
    IsSharp (diagπ (rowπ aug ρ)) :=
  isSharp_diag_of_rows _ fun m => isSharp_of_kanFibration _ (rlp_J_rowπ aug ρ hZq m)

/-! ### The vertex fibres -/

section VertexFibre

variable (y : (TopCat.toSSet.obj B) _⦋0⦌) (b : B) (hb : TopCat.toSSetObj₀Equiv y = b)

include hb in
theorem fibι_over : diag.map (singMap (fibι aug ρ b)) ≫ diagπ (rowπ aug ρ) = SSet.const y := by
  have hy : y = TopCat.toSSetObj₀Equiv.symm b := by rw [← hb, Equiv.symm_apply_apply]
  subst hy
  ext n : 1
  change (TopCat.toSSet.map ((fibι aug ρ b).app n)).app n ≫ (TopCat.toSSet.map (zB aug ρ n)).app n = _
  rw [← NatTrans.comp_app, ← Functor.map_comp]
  exact NatTrans.congr_app (congrArg TopCat.toSSet.map (fiberTopι_comp (zB aug ρ n) b) |>.trans
    (TopCat.toSSet_map_const _ b)) n

/-- **The strict simplicial fibre of the diagonal over `y` is `diag R_b Z_{•,b}`.** -/
def toFibD : diag.obj (singBis (fibZ aug ρ b)) ⟶ (fibre (diagπ (rowπ aug ρ)) y : SSet.{u}) :=
  liftFibre y (diag.map (singMap (fibι aug ρ b))) (fibι_over aug ρ y b hb)

@[reassoc (attr := simp)]
theorem toFibD_ι : toFibD aug ρ y b hb ≫ (fibre (diagπ (rowπ aug ρ)) y).ι = diag.map (singMap (fibι aug ρ b)) :=
  rfl

instance isIso_toFibD : IsIso (toFibD aug ρ y b hb) := by
  suffices ∀ n, IsIso ((toFibD aug ρ y b hb).app n) from NatIso.isIso_of_isIso_app _
  intro n
  have h : IsIso ((toFibre (p := zB aug ρ n) y b hb).app n) := inferInstance
  rw [isIso_iff_bijective] at h ⊢
  exact h

/-- **The fibre map of `diagAug aug` over `y` is `diagAug (fibAug b)`**, under `toFibD` and `toFibre`. -/
theorem toFibD_vfib :
    toFibD aug ρ y b hb ≫ vfib (diagAug aug) (diagAug_over aug ρ) y =
      diagAug (fibAug aug ρ b) ≫ toFibre (p := ρ) y b hb := by
  rw [← cancel_mono (fibre (TopCat.toSSet.map ρ) y).ι, Category.assoc, vfib_ι, toFibD_ι_assoc, Category.assoc,
    toFibre_ι]
  ext n : 1
  change (TopCat.toSSet.map ((fibι aug ρ b).app n)).app n ≫ (TopCat.toSSet.map (aug.app n)).app n =
    (TopCat.toSSet.map ((fibAug aug ρ b).app n)).app n ≫ (TopCat.toSSet.map (fiberTopι ρ b)).app n
  have h := congrArg (fun g => (TopCat.toSSet.map g).app n) (fibι_aug aug ρ b n)
  simp only [Functor.map_comp, NatTrans.comp_app] at h
  exact h

end VertexFibre

attribute [local instance] KanQuillen.modelCategory

end StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows
