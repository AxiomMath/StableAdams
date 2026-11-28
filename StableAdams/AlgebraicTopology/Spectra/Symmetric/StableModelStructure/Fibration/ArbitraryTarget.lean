module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCylinder.Deformation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.RightUnitor
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMapHomotopyCartesian
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`-injectivity for an arbitrary target

The cylinder retraction `r : Cyl f ⟶ B` of any map `f : A ⟶ B` of symmetric spectra induces a weak
equivalence `Map(r, X)` of mapping complexes into EVERY symmetric spectrum `X`
(`mapG_cylRetr_weak_all`): the module-tensor cylinder `Cyl f` is isomorphic to the monoidal
cylinder `CylE f` (`cylToE`, `cylRetr_eq`), which deforms onto `B` by the tensor homotopy
`max : I₊ ∧ I₊ ⟶ I₊` (`cylH`), and a tensor homotopy induces a simplicial homotopy of mapping
complexes. No fibrancy of `X` is used.

Consequently the corner and lifting characterizations hold with no level-Kan hypothesis on the
target:

* `cornerMap_c_iff`: for a level fibration `q : E ⟶ B`, `Map(c_n, q)` is a trivial Kan fibration iff
  the adjoint structure square of `q` at `n` is homotopy cartesian;
* `rlp_genJ_iff_hc`: `J.rlp q ↔ levelF q ∧ ∀ n, IsAdjSquareHC q n`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory
  MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.RelSmash StableAdams.SectionedFibrationClassification.SymSp.ModLim StableAdams.SectionedFibrationClassification.SymSp.Inj StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

local notation "𝕊" => SymmetricSequence.sphere

/-- The two unit identifications of `A ⊗ S⁰` agree. -/
theorem tk_unit (A : SymmetricSpectrum) :
    (relFreeIso 𝕊 A ((seqFree 0).obj (𝟙_ PointedSSet.{0}))).hom ≫ (tensorUnitIso A).hom =
      A ◁ freeZeroUnitIso.hom ≫ (ρ_ A).hom := by
  have h := relFreeIso_inv_unitor 𝕊 A ((seqFree 0).obj (𝟙_ _)) unitSeqIso.hom freeZeroUnitIso.hom
    freeZeroUnitIso_hom_hom
  exact (congrArg (fun φ => (relFreeIso 𝕊 A ((seqFree 0).obj (𝟙_ PointedSSet.{0}))).hom ≫ φ)
    h.symm).trans (Iso.hom_inv_id_assoc _ _)

/-- The comparison `A ⊗ F₀K ≅ A ⊙ F₀^{seq}K` of the two simplicial tensors. -/
noncomputable abbrev tkA (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (TK.obj A).obj K ≅ (spTensor.obj A).obj K :=
  (tkIso.app A).app K

@[reassoc]
lemma tk_natK (A : SymmetricSpectrum) {K K' : PointedSSet.{0}} (j : K ⟶ K') :
    (TK.obj A).map j ≫ (tkA A K').hom = (tkA A K).hom ≫ (spTensor.obj A).map j :=
  (tkIso.app A).hom.naturality j

@[reassoc]
lemma tk_natK' (A : SymmetricSpectrum) {K K' : PointedSSet.{0}} (j : K ⟶ K') :
    A ◁ (freeSpectrum 0).map j ≫ (tkA A K').hom = (tkA A K).hom ≫ (spTensor.obj A).map j :=
  (tkIso.app A).hom.naturality j

lemma tk_natA {A A' : SymmetricSpectrum} (g : A ⟶ A') (K : PointedSSet.{0}) :
    (TK.map g).app K ≫ (tkA A' K).hom = (tkA A K).hom ≫ (spTensor.map g).app K :=
  NatTrans.congr_app (tkIso.hom.naturality g) K

lemma εIso_inv_freeZero : (Functor.Monoidal.εIso (freeSpectrum 0)).inv = freeZeroUnitIso.hom := by
  apply Iso.inv_ext
  rw [Functor.Monoidal.εIso_hom, freeZero_ε, Iso.inv_hom_id]

lemma tk_eU (A : SymmetricSpectrum) :
    (tkA A (𝟙_ _)).hom ≫ (tensorUnitIso A).hom = eU (L := freeSpectrum 0) A := by
  rw [eU, εIso_inv_freeZero]
  exact tk_unit A

/-- `- ⊗ F₀ K` agrees with the module tensor `- ⊙ F₀^{seq} K`, hence preserves colimits. -/
noncomputable def tensorRightIso (K : PointedSSet.{0}) :
    spTensor.flip.obj K ≅ tensorRight ((freeSpectrum 0).obj K) :=
  NatIso.ofComponents (fun A => (tkA A K).symm) (fun {A A'} g => by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc]
    change ((tkA A K).hom ≫ (spTensor.map g).app K) ≫ (tkA A' K).inv = _
    rw [← tk_natA, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl)

instance preservesColimitsOfShape_tensorRight_freeZero (K : PointedSSet.{0}) :
    PreservesColimitsOfShape WalkingSpan (tensorRight ((freeSpectrum 0).obj K)) :=
  preservesColimitsOfShape_of_natIso (tensorRightIso K)

variable {A B : SymmetricSpectrum} (f : A ⟶ B)

/-- The comparison of the module-tensor mapping cylinder with the monoidal one. -/
noncomputable def cylToE : Cyl f ⟶ CylE (L := freeSpectrum 0) f :=
  pushout.map _ _ _ _ (tkA A Iplus).inv (𝟙 B) (tkA A (𝟙_ _)).inv
    (by rw [Iso.eq_inv_comp, ← Category.assoc, ← tk_natK, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]; rfl)
    (by rw [Category.comp_id, Iso.eq_inv_comp, ← Category.assoc, tk_eU])

instance isIso_cylToE : IsIso (cylToE f) := by
  unfold cylToE; infer_instance

/-- The original retraction factors through the comparison. -/
theorem cylRetr_eq : cylRetr f = cylToE f ≫ retrE f := by
  apply pushout.hom_ext
  · rw [cylRetr, cylToE, pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc, retrE,
      pushout.inl_desc, ← tk_eU, Category.assoc, tk_natK'_assoc, Iso.inv_hom_id_assoc]
  · rw [cylRetr, cylToE, pushout.inr_desc, pushout.inr_desc_assoc, Category.assoc, retrE,
      pushout.inr_desc, Category.id_comp]

/-- A mapping bifunctor sends isomorphisms in the first variable to weak equivalences
(generic: proved for a variable bifunctor, so it instantiates without unfolding). -/
lemma functor_op_isIso_weak {C D : Type*} [Category C] [Category D]
    (G : Cᵒᵖ ⥤ D ⥤ PointedSSet.{0}) {A A' : C} (φ : A ⟶ A') [IsIso φ] (X : D) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((G.map φ.op).app X).right :=
  weak_iso_right ((G.mapIso (asIso φ).op).app X)

/-- **`Map(r, X)` is weak for every target `X`**: the cylinder retraction of any map of symmetric
spectra induces a weak equivalence of mapping complexes into an arbitrary symmetric spectrum. -/
theorem mapG_cylRetr_weak_all (X : SymmetricSpectrum) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map (cylRetr f).op).app X).right := by
  have hE := mapR_retrE_weak (L := freeSpectrum 0) f
    (show ParamAdj.tensL (freeSpectrum 0) ⊣₂ MapG from mapAdj₂) X
  have hI := functor_op_isIso_weak MapG (cylToE f) X
  rw [cylRetr_eq, mapG_comp_right]
  exact hE.comp hI

/-- **`Map(c_n, q)` is a trivial Kan fibration iff the adjoint structure square is homotopy
cartesian**, for every level fibration `q` (no hypothesis on the target). -/
theorem cornerMap_c_iff {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : levelF q) (n : ℕ) :
    SSet.modelCategoryQuillen.I.rlp (cornerMap (c n) q) ↔ IsAdjSquareHC q n := by
  have hA := free_cof_initial (n + 1) PointedSSet.circle
  have hP := free_cof_initial n (𝟙_ PointedSSet.{0})
  have hc : genI.rlp.llp (c n) := cylIncl_cof (lam n) hA hP
  rw [cornerMap, cornerMap_rlpI_iff_hc (c n) hc hA q hq]
  have hlam : ∀ X : SymmetricSpectrum, ((MapG.map (lam n).op).app X).right =
      ((MapG.map (cylRetr (lam n)).op).app X).right ≫ ((MapG.map (c n).op).app X).right := fun X => by
    rw [← mapG_comp_right, c, cylIncl_cylRetr]
  rw [← hc_congr_left ((MapG.obj (op ((freeSpectrum (n + 1)).obj PointedSSet.circle))).map q).right
    ((MapG.map (lam n).op).app B).right ((MapG.map (c n).op).app B).right
    ((MapG.map (lam n).op).app E).right
    ((MapG.obj (op ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})))).map q).right
    ((MapG.map (c n).op).app E).right ((MapG.obj (op (Cyl (lam n)))).map q).right
    (mapG_nat_right (lam n) q) (mapG_nat_right (c n) q)
    ((MapG.map (cylRetr (lam n)).op).app B).right ((MapG.map (cylRetr (lam n)).op).app E).right
    (hlam B) (hlam E) (mapG_nat_right (cylRetr (lam n)) q).symm (mapG_cylRetr_weak_all (lam n) B)
    (mapG_cylRetr_weak_all (lam n) E)]
  have hl : ∀ X : SymmetricSpectrum, ((MapG.map (lam n).op).app X).right ≫ (phiC n X).hom.right =
      (phiS n X).hom.right ≫ (adjStruct X n).right := fun X =>
    congrArg CommaMorphism.right (show (MapG.map (lam n).op).app X ≫ (phiC n X).hom =
        (phiS n X).hom ≫ adjStruct X n by
      rw [phiC_hom, phiS_hom, Category.assoc]
      exact lam_map X n)
  have hnC : ((MapG.obj (op ((freeSpectrum (n + 1)).obj PointedSSet.circle))).map q).right ≫
      (phiC n B).hom.right = (phiC n E).hom.right ≫ (Ωs.map ((evSpectrum (n + 1)).map q)).right :=
    congrArg CommaMorphism.right ((phiG (n + 1) PointedSSet.circle).hom.naturality q)
  have hnS : ((MapG.obj (op ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})))).map q).right ≫
      (phiS n B).hom.right = (phiS n E).hom.right ≫ ((evSpectrum n).map q).right :=
    congrArg CommaMorphism.right (show
        (MapG.obj (op ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})))).map q ≫ (phiS n B).hom =
          (phiS n E).hom ≫ (evSpectrum n).map q by
      rw [phiS_hom, phiS_hom, ← Category.assoc, (phiG n (𝟙_ PointedSSet.{0})).hom.naturality q,
        Category.assoc, Category.assoc]
      erw [unitHomIso_natural])
  exact hc_congr_iso _ _ _ _ _ _ _ _ _ _
    (phiC n E).hom.right (phiS n B).hom.right (phiC n B).hom.right (phiS n E).hom.right hnC (hl B)
    (hl E) hnS (weak_iso_right _) (weak_iso_right _) (weak_iso_right _) (weak_iso_right _)

/-- **`J`-injective maps of symmetric spectra**: exactly the level fibrations whose adjoint
structure squares are all homotopy cartesian (arbitrary target). -/
theorem rlp_genJ_iff_hc {E B : SymmetricSpectrum} (q : E ⟶ B) :
    J.rlp q ↔ levelF q ∧ ∀ n, IsAdjSquareHC q n := by
  rw [rlp_genJ_iff]
  exact ⟨fun h => ⟨h.1, fun n => (cornerMap_c_iff q h.1 n).1 (h.2 n)⟩,
    fun h => ⟨h.1, fun n => (cornerMap_c_iff q h.1 n).2 (h.2 n)⟩⟩

end StableAdams.ConnectiveComplexKTheory.SymStab
