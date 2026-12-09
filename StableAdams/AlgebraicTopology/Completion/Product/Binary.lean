module

public import StableAdams.AlgebraicTopology.Completion.Product.DoubleResolution
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Fubini
public import StableAdams.AlgebraicTopology.Completion.Product.RowColumnSplitting
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Product
import StableAdams.AlgebraicTopology.Completion.Product.Pairing
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The binary product comparison for pointed inputs

The core of `proof-affine-completion-finite-product-projections`, for an arbitrary commutative
ring `R` and the fixed affine compatible-family totalization `F_R = Tot ∘ C_{A_R}`
(`affineCompletion R = resolutionFunctor (simplicialMonad R) ⋙ Tot`).

For simplicial sets `X, Y` *with chosen vertices* (used only as witnesses), the projection
comparison `π = (F_R pr_X, F_R pr_Y) : F_R(X × Y) ⟶ F_R X × F_R Y` is a weak equivalence
(`isWeakEquivalence_projComparison_of_vertices`).

Proof (record `proof-double-affine-resolution-product-span` + the comparison step). Put
`B = C X × C Y` and `V^{j,i} = A^{i+1} B^j`. `D = Tot_j Tot_i V`, `D' = Tot_i Tot_j V`
(`fubiniIso`).
* column map `b_B = Tot (η_{B^j}) : F X × F Y ≅ Tot B ⟶ D`: each `B^j` is a product of free
  algebras, so `η_{B^j}` is a weak equivalence (algebra right splitting); `B` and `j ↦ Tot_i V`
  are Reedy fibrant (joint linear matching); totalization invariance.
* row map `a_B = Tot (θ) : F(X × Y) ⟶ D'`, `θ_i : A^{i+1}(X × Y) ⟶ Tot_j A^{i+1} B^j` the
  totalized row coaugmentation, a weak equivalence by the left splitting `A^i(A m ≫ μ)`;
  `C(X × Y)` and `i ↦ Tot_j V` are Reedy fibrant.
* The same for `(C X, X)` and `(C Y, Y)`. The projections give `ρ : D_B ⟶ D_X × D_Y` and
  `ρ' : D'_B ⟶ D'_X × D'_Y`, with the exact equations `b_B ρ = (b_X × b_Y) ∘ (Tot product iso)`,
  `a_B ρ' = (a_X × a_Y) π` and Fubini naturality `ρ ∘ fub = fub ∘ ρ'`. Two-out-of-three.

Deviation from the record: the row splitting is built from the lax monoidal structure
`m : A U × A V ⟶ A (U × V)` of the affine monad (`productRowData`) directly on the unpointed affine
functor, instead of the reduced free module decomposition `L(X × Y) ≅ LX ⊕ LY ⊕ LX ⊗ LY`; the
two-out-of-three step compares `D_B` with `D_X × D_Y` (the record's `D(X,*) × D(*,Y)` up to the
canonical singleton identifications) and uses `D'` for the row maps, so that no compatibility
of Fubini with `a` is needed.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AffineProducts

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SplitAugmentedTot StableAdams.ArithmeticFractureSquare.Reedy StableAdams.GammaSpaceHomotopyTheory

variable (R : Type u) [CommRing R]

/-- The fixed affine completion `F_R = Tot ∘ C_{A_R}`. -/
abbrev affineCompletion : SSet.{u} ⥤ SSet.{u} := resolutionFunctor (simplicialMonad R) ⋙ Tot

/-- **The projection comparison** `(F_R pr_X, F_R pr_Y) : F_R(X × Y) ⟶ F_R X × F_R Y`. -/
def projComparison (X Y : SSet.{u}) :
    (affineCompletion R).obj (X ⊗ Y) ⟶ (affineCompletion R).obj X ⊗ (affineCompletion R).obj Y :=
  lift ((affineCompletion R).map (fst X Y)) ((affineCompletion R).map (snd X Y))

/-! ### Columns -/

section Columns

variable {R}

/-- The column unit `Z ⟶ (j ↦ F_R Z^j)`. -/
def colUnit (Z : CosimplicialObject SSet.{u}) : Z ⟶ affineDouble R Z ⋙ Tot where
  app j := unitT (simplicialMonad R) (Z.obj j)
  naturality _ _ α := unitT_naturality (simplicialMonad R) (Z.map α)

/-- The column map `b_Z : Tot Z ⟶ Tot_j F_R Z^j`. -/
abbrev bmap (Z : CosimplicialObject SSet.{u}) :
    Tot.obj Z ⟶ Tot.obj (affineDouble R Z ⋙ Tot) := Tot.map (colUnit Z)

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

theorem isWeakEquivalence_bmap {Z : CosimplicialObject SSet.{u}} (P : PointedCosimplicial Z)
    (hZ : IsFibrant (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.toReedy Z))
    (hu : ∀ j, SSetW.IsWeakEquivalence (unitT (simplicialMonad R) (Z.obj j))) :
    SSetW.IsWeakEquivalence (bmap (R := R) Z) :=
  StableAdams.ArithmeticFractureSquare.BKCoefficient.tot_weakEquivalence_of_reedy _ hZ
    ((StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.reedyFibrant_iff_isFibrant _).1
      (affine_double_reedyFibrant R P).1) hu

end Columns

/-! ### Rows -/

section Rows

variable {R} {S : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
  (ε : (CosimplicialObject.const SSet.{u}).obj S ⟶ Z)

/-- The row coaugmentation `A^{i+1} S ⟶ A^{i+1} Z^•`. -/
def rowCoaug (i : SimplexCategory) :
    (CosimplicialObject.const SSet.{u}).obj ((resolution (simplicialMonad R) S).obj i) ⟶
      (affineDouble R Z).flip.obj i where
  app j := pwMap (simplicialMonad R) (i.len + 1) (ε.app j)
  naturality j j' α := by
    change 𝟙 _ ≫ pwMap (simplicialMonad R) (i.len + 1) (ε.app j') =
      pwMap (simplicialMonad R) (i.len + 1) (ε.app j) ≫
        pwMap (simplicialMonad R) (i.len + 1) (Z.map α)
    rw [Category.id_comp, ← pwMap_comp]
    congr 1
    simpa using ε.naturality α

/-- The row map components `θ_i : A^{i+1} S ⟶ Tot_j A^{i+1} Z^j`. -/
def rowTheta : resolution (simplicialMonad R) S ⟶ (affineDouble R Z).flip ⋙ Tot where
  app i := totLift (rowCoaug ε i)
  naturality i i' α := by
    refine (comp_totLift _ _).trans (Eq.trans ?_ (totLift_comp _ _).symm)
    congr 1
    refine NatTrans.ext (funext fun j => ?_)
    change 𝟙 _ ≫ wordMap (simplicialMonad R) S _ _ _ _ ≫
        pwMap (simplicialMonad R) (i'.len + 1) (ε.app j) =
      pwMap (simplicialMonad R) (i.len + 1) (ε.app j) ≫ wordMap (simplicialMonad R) (Z.obj j) _ _ _ _
    rw [Category.id_comp]
    exact wordMap_natural (simplicialMonad R) S (ε.app j) _ _

/-- The row map `a : F_R S ⟶ Tot_i Tot_j A^{i+1} Z^j`. -/
abbrev amap : (affineCompletion R).obj S ⟶ Tot.obj ((affineDouble R Z).flip ⋙ Tot) :=
  Tot.map (rowTheta ε)

variable {ε}

/-- Left splittings of all rows from row data. -/
def rowSplit (D : RowData (simplicialMonad R) ε) (n : ℕ) : LeftSplitting (rowCoaug (R := R) ε ⦋n⦌) :=
  match n with
  | 0 => D.leftSplitting
  | n + 1 => mapLeftSplitting (simplicialMonad R).toFunctor (rowSplit D n)

lemma isWeakEquivalence_totLift_rowCoaug (D : RowData (simplicialMonad R) ε) (n : ℕ) :
    SSetW.IsWeakEquivalence (totLift (rowCoaug (R := R) ε ⦋n⦌)) :=
  ((split_augmented_cosimplicial_totalization
    (⟨_, _, rowCoaug (R := R) ε ⦋n⦌⟩ : CosimplicialObject.Augmented SSet.{u})).1
    (rowSplit D n)).2.2

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

theorem isWeakEquivalence_amap (P : PointedCosimplicial Z) (s₀ : S _⦋0⦌)
    (D : RowData (simplicialMonad R) ε) : SSetW.IsWeakEquivalence (amap (R := R) ε) :=
  StableAdams.ArithmeticFractureSquare.BKCoefficient.tot_weakEquivalence_of_reedy _
    (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma R S s₀).2.1
    ((StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.reedyFibrant_iff_isFibrant _).1
      (affine_double_reedyFibrant R P).2)
    (fun i => by
      induction i using SimplexCategory.rec with | _ n => ?_
      exact isWeakEquivalence_totLift_rowCoaug D n)

end Rows

/-! ### The binary comparison -/

section Binary

variable {R}

local notation "T" => simplicialMonad R

/-- The coaugmentation of `C X × C Y` by `X × Y`. -/
def prodCoaug (X Y : SSet.{u}) :
    (CosimplicialObject.const SSet.{u}).obj (X ⊗ Y) ⟶ resolution T X ⊗ resolution T Y :=
  (augTensor (augmentedResolution T X) (augmentedResolution T Y)).hom

/-- The coaugmentation of `C X` by `X`. -/
def resCoaug (X : SSet.{u}) : (CosimplicialObject.const SSet.{u}).obj X ⟶ resolution T X :=
  (augmentedResolution T X).hom

/-- The bicosimplicial projections. -/
abbrev gX (X Y : SSet.{u}) : affineDouble R (resolution T X ⊗ resolution T Y) ⟶
    affineDouble R (resolution T X) :=
  Functor.whiskerRight (fst _ _) (resolutionFunctor T)

abbrev gY (X Y : SSet.{u}) : affineDouble R (resolution T X ⊗ resolution T Y) ⟶
    affineDouble R (resolution T Y) :=
  Functor.whiskerRight (snd _ _) (resolutionFunctor T)

/-- `ρ : D_B ⟶ D_X × D_Y`. -/
abbrev rho (X Y : SSet.{u}) := lift (Tot.map (Functor.whiskerRight (gX (R := R) X Y) Tot))
  (Tot.map (Functor.whiskerRight (gY (R := R) X Y) Tot))

/-- `ρ' : D'_B ⟶ D'_X × D'_Y`. -/
abbrev rho' (X Y : SSet.{u}) := lift (Tot.map (Functor.whiskerRight (flipHom (gX (R := R) X Y)) Tot))
  (Tot.map (Functor.whiskerRight (flipHom (gY (R := R) X Y)) Tot))

lemma pwMap_comp_eq₂ {n : ℕ} {A B B' C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'}
    {g' : B' ⟶ C} (e : f ≫ g = f' ≫ g') :
    pwMap T n f ≫ pwMap T n g = pwMap T n f' ≫ pwMap T n g' := by
  rw [← pwMap_comp, e, pwMap_comp]

lemma colUnit_comp_fst (X Y : SSet.{u}) :
    colUnit (R := R) (resolution T X ⊗ resolution T Y) ≫ Functor.whiskerRight (gX X Y) Tot =
      fst _ _ ≫ colUnit (resolution T X) := by
  refine NatTrans.ext (funext fun j => ?_)
  exact (unitT_naturality T (fst ((resolution T X).obj j) ((resolution T Y).obj j))).symm

lemma colUnit_comp_snd (X Y : SSet.{u}) :
    colUnit (R := R) (resolution T X ⊗ resolution T Y) ≫ Functor.whiskerRight (gY X Y) Tot =
      snd _ _ ≫ colUnit (resolution T Y) := by
  refine NatTrans.ext (funext fun j => ?_)
  exact (unitT_naturality T (snd ((resolution T X).obj j) ((resolution T Y).obj j))).symm

/-- `b_B ρ = (b_X × b_Y) ∘ (Tot product iso)`. -/
theorem bmap_rho (X Y : SSet.{u}) :
    bmap (resolution T X ⊗ resolution T Y) ≫ rho X Y =
      (totProdIso (resolution T X) (resolution T Y)).hom ≫ (bmap _ ⊗ₘ bmap _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← Tot.map_comp, colUnit_comp_fst, Tot.map_comp, Category.assoc,
      tensorHom_fst, totProdIso_hom, lift_fst_assoc]
  · rw [Category.assoc, lift_snd, ← Tot.map_comp, colUnit_comp_snd, Tot.map_comp, Category.assoc,
      tensorHom_snd, totProdIso_hom, lift_snd_assoc]

lemma rowTheta_comp_fst (X Y : SSet.{u}) :
    rowTheta (R := R) (prodCoaug (R := R) X Y) ≫ Functor.whiskerRight (flipHom (gX X Y)) Tot =
      resolutionMap T (fst X Y) ≫ rowTheta (resCoaug (R := R) X) := by
  refine NatTrans.ext (funext fun i => ?_)
  refine (totLift_comp _ _).trans (Eq.trans ?_ (comp_totLift _ _).symm)
  congr 1
  refine NatTrans.ext (funext fun j => ?_)
  change pwMap T (i.len + 1) ((prodCoaug (R := R) X Y).app j) ≫ pwMap T (i.len + 1) (fst _ _) =
    𝟙 _ ≫ pwMap T (i.len + 1) (fst X Y) ≫ pwMap T (i.len + 1) ((resCoaug (R := R) X).app j)
  rw [Category.id_comp]
  exact pwMap_comp_eq₂ (tensorHom_fst _ _)

lemma rowTheta_comp_snd (X Y : SSet.{u}) :
    rowTheta (R := R) (prodCoaug (R := R) X Y) ≫ Functor.whiskerRight (flipHom (gY X Y)) Tot =
      resolutionMap T (snd X Y) ≫ rowTheta (resCoaug (R := R) Y) := by
  refine NatTrans.ext (funext fun i => ?_)
  refine (totLift_comp _ _).trans (Eq.trans ?_ (comp_totLift _ _).symm)
  congr 1
  refine NatTrans.ext (funext fun j => ?_)
  change pwMap T (i.len + 1) ((prodCoaug (R := R) X Y).app j) ≫ pwMap T (i.len + 1) (snd _ _) =
    𝟙 _ ≫ pwMap T (i.len + 1) (snd X Y) ≫ pwMap T (i.len + 1) ((resCoaug (R := R) Y).app j)
  rw [Category.id_comp]
  exact pwMap_comp_eq₂ (tensorHom_snd _ _)

/-- `a_B ρ' = (a_X × a_Y) π`. -/
theorem amap_rho' (X Y : SSet.{u}) :
    amap (prodCoaug (R := R) X Y) ≫ rho' X Y =
      projComparison R X Y ≫ (amap (resCoaug (R := R) X) ⊗ₘ
        amap (resCoaug (R := R) Y)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, projComparison, lift_fst_assoc]
    exact (Tot.map_comp _ _).symm.trans ((congrArg Tot.map (rowTheta_comp_fst X Y)).trans
      (Tot.map_comp _ _))
  · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, projComparison, lift_snd_assoc]
    exact (Tot.map_comp _ _).symm.trans ((congrArg Tot.map (rowTheta_comp_snd X Y)).trans
      (Tot.map_comp _ _))

/-- Fubini naturality: `ρ ∘ fub = fub ∘ ρ'`. -/
theorem rho_fubini (X Y : SSet.{u}) :
    rho (R := R) X Y ≫ ((fubiniIso _).hom ⊗ₘ (fubiniIso _).hom) =
      (fubiniIso _).hom ≫ rho' X Y := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, fubiniIso_naturality, Category.assoc,
      lift_fst]
  · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, fubiniIso_naturality, Category.assoc,
      lift_snd]

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

/-- **The binary product comparison for inputs with vertices.** -/
theorem isWeakEquivalence_projComparison_of_vertices {X Y : SSet.{u}} (x₀ : X _⦋0⦌)
    (y₀ : Y _⦋0⦌) : SSetW.IsWeakEquivalence (projComparison R X Y) := by
  let PX := resolutionPointed (R := R) X x₀
  let PY := resolutionPointed (R := R) Y y₀
  have fX := (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma R X x₀).2.1
  have fY := (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma R Y y₀).2.1
  -- columns
  have hbB : SSetW.IsWeakEquivalence (bmap (R := R) (resolution T X ⊗ resolution T Y)) :=
    isWeakEquivalence_bmap (tensorPointed PX PY) (isFibrant_tensor fX fY) fun j =>
      isWeakEquivalence_unitT_prod T ((simplicialMonad R).μ.app _) ((simplicialMonad R).μ.app _) ((simplicialMonad R).left_unit _) ((simplicialMonad R).assoc _).symm
        ((simplicialMonad R).left_unit _) ((simplicialMonad R).assoc _).symm
  have hbX : SSetW.IsWeakEquivalence (bmap (R := R) (resolution T X)) :=
    isWeakEquivalence_bmap PX fX fun j => isWeakEquivalence_unitT_free T _
  have hbY : SSetW.IsWeakEquivalence (bmap (R := R) (resolution T Y)) :=
    isWeakEquivalence_bmap PY fY fun j => isWeakEquivalence_unitT_free T _
  -- rows
  have haB := isWeakEquivalence_amap (tensorPointed PX PY) ((x₀, y₀) : (X ⊗ Y) _⦋0⦌)
    (productRowData T X Y)
  have haX := isWeakEquivalence_amap PX x₀ (resolutionRowData T X)
  have haY := isWeakEquivalence_amap PY y₀ (resolutionRowData T Y)
  -- `ρ` and `ρ'`
  have hρ : SSetW.IsWeakEquivalence (rho (R := R) X Y) := by
    refine SSetW.IsWeakEquivalence.of_comp_right hbB ?_
    rw [bmap_rho]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_tensorHom hbX hbY)
  have hρ' : SSetW.IsWeakEquivalence (rho' (R := R) X Y) := by
    have e : rho' (R := R) X Y = (fubiniIso _).inv ≫ rho X Y ≫
        ((fubiniIso _).hom ⊗ₘ (fubiniIso _).hom) := by
      rw [rho_fubini, Iso.inv_hom_id_assoc]
    rw [e]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp
      (hρ.comp (SSetW.isWeakEquivalence_of_isIso _))
  -- the comparison
  have h2 : SSetW.IsWeakEquivalence (projComparison R X Y ≫
      (amap (resCoaug (R := R) X) ⊗ₘ amap (resCoaug (R := R) Y))) := by
    rw [← amap_rho']
    exact haB.comp hρ'
  exact SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_tensorHom haX haY) h2

end Binary

end StableAdams.ArithmeticFractureSquare.AffineProducts
