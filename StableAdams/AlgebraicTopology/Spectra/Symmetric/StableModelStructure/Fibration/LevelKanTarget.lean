module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMapHomotopyCartesian
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`-injectivity and the adjoint structure squares (level-Kan targets)

For a level fibration `q : E ⟶ B` with `B` level Kan (`IsLevelKan B`):

* `cornerMap_c_iff_of_levelKan`: the corner map `Map(c_n, q)` is a trivial Kan fibration iff the
  adjoint structure square `E_n → Ωs E_{n+1}` over `B_n → Ωs B_{n+1}` is homotopy cartesian.
  Route: projective SM7 makes `Map(c_n, q)` a Kan fibration (`c_n` is a
  projective cofibration, `cylIncl_cof`); its weak-equivalence condition is the homotopy-cartesian
  square of `Map(-, q)` along `c_n` (`cornerMap_rlpI_iff_hc`); the cylinder retraction `r_n` is a
  level weak equivalence between cofibrant spectra, so `Map(r_n, -)` is weak on the level-Kan `E`, `B`
  and identifies that square with the one along `λ_n = c_n ≫ r_n`; the free adjunction (`phiG`,
  `lam_map`) identifies the latter with the adjoint structure square.
* `rlp_genJ_iff_hc_of_levelKan`: `J.rlp q ↔ levelF q ∧ ∀ n, IsAdjSquareHC q n`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory

set_option linter.style.haveILetI false

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- `op` of a composite (generic; elaborated through `CategoryStruct.toQuiver`, the path used
throughout this file). -/
lemma opCS_comp {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).op = g.op ≫ f.op := rfl

lemma opCS_id {C : Type*} [Category C] (X : C) : (𝟙 X).op = 𝟙 (op X) := rfl

/-- Free spectra are projectively cofibrant (in the `llp` form). -/
lemma free_cof_initial (k : ℕ) (K : PointedSSet.{0}) :
    genI.rlp.llp (initial.to ((freeSpectrum k).obj K)) := by
  letI := projLevelModel
  exact (HomotopicalAlgebra.cofibration_iff _).1 ((isCofibrant_iff _).1 (free_isCofibrant k K))

lemma isLevelKan_of_levelF {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : levelF q)
    (hB : IsLevelKan B) : IsLevelKan E := by
  intro n
  have e : terminal.from E = q ≫ terminal.from B := terminal.hom_ext _ _
  rw [e, lev_comp]
  exact SSet.modelCategoryQuillen.J.rlp.comp_mem _ _ (hq n) (hB n)

/-- Functoriality of a mapping bifunctor in the first variable, on underlying simplicial sets
(generic: proved for a variable bifunctor, so it instantiates without unfolding). -/
lemma functor_op_comp_right {C : Type*} [Category C] {D : Type*} [Category D]
    (G : Cᵒᵖ ⥤ D ⥤ PointedSSet.{0}) {A A' A'' : C} (i : A ⟶ A') (j : A' ⟶ A'') (X : D) :
    ((G.map (i ≫ j).op).app X).right = ((G.map j.op).app X).right ≫ ((G.map i.op).app X).right := by
  rw [opCS_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]
  rfl

lemma functor_op_id_right {C : Type*} [Category C] {D : Type*} [Category D]
    (G : Cᵒᵖ ⥤ D ⥤ PointedSSet.{0}) (A : C) (X : D) :
    ((G.map (𝟙 A).op).app X).right = 𝟙 _ := by
  rw [opCS_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

/-- Restriction is functorial, on underlying simplicial sets. -/
lemma mapG_comp_right {A A' A'' : SymmetricSpectrum} (i : A ⟶ A') (j : A' ⟶ A'')
    (X : SymmetricSpectrum) :
    ((MapG.map (i ≫ j).op).app X).right =
      ((MapG.map j.op).app X).right ≫ ((MapG.map i.op).app X).right :=
  functor_op_comp_right MapG i j X

lemma weak_iso_right {X Y : PointedSSet.{0}} (e : X ≅ Y) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence e.hom.right := by
  haveI : IsIso e.hom.right := ⟨⟨e.inv.right, congrArg CommaMorphism.right e.hom_inv_id,
    congrArg CommaMorphism.right e.inv_hom_id⟩⟩
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- `Map(j, X)` is a trivial Kan fibration for a projective trivial cofibration `j` and level-Kan
`X` (projective SM7 against `X ⟶ *`). -/
lemma mapG_rlpI_of_trivCof {Y Y' : SymmetricSpectrum} (j : Y ⟶ Y') (hj : genJ0.rlp.llp j)
    (X : SymmetricSpectrum) (hX : IsLevelKan X) :
    SSet.modelCategoryQuillen.I.rlp ((MapG.map j.op).app X).right := by
  haveI := (mapAdj₂.adj Y).rightAdjoint_preservesLimits
  haveI := (mapAdj₂.adj Y').rightAdjoint_preservesLimits
  exact (sm7 j (genJ0_cof_le_genI_cof _ hj) (terminal.from X) hX
    (Functor.PullbackObjObj.ofIsTerminal MapG j (terminal.from X) terminalIsTerminal)).2.1 hj

/-- `Map(r, X)` is weak for the cylinder retraction and level-Kan `X`. -/
lemma mapG_cylRetr_weak {A B : SymmetricSpectrum} (f : A ⟶ B) (hA : genI.rlp.llp (initial.to A))
    (X : SymmetricSpectrum) (hX : IsLevelKan X) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map (cylRetr f).op).app X).right := by
  have hj := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _
    (mapG_rlpI_of_trivCof (cylTop f) (cylTop_trivCof f hA) X hX)
  refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hj ?_
  rw [← mapG_comp_right, cylTop_cylRetr]
  rw [functor_op_id_right MapG B X]
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _

/-- `Map(F_{n+1}C, X) ≅ Map_*(C, X_{n+1})`. -/
noncomputable def phiC (n : ℕ) (X : SymmetricSpectrum) :=
  (phiG (n + 1) PointedSSet.circle).app X

/-- `Map(F_nS⁰, X) ≅ Map_*(S⁰, X_n) ≅ X_n`. -/
noncomputable def phiS (n : ℕ) (X : SymmetricSpectrum) :=
  (phiG n (𝟙_ PointedSSet.{0})).app X ≪≫ unitHomIso ((evSpectrum n).obj X)

lemma phiC_hom (n : ℕ) (X : SymmetricSpectrum) :
    (phiC n X).hom = (phiG (n + 1) PointedSSet.circle).hom.app X := rfl

lemma phiS_hom (n : ℕ) (X : SymmetricSpectrum) :
    (phiS n X).hom = (phiG n (𝟙_ PointedSSet.{0})).hom.app X ≫ (unitHomIso _).hom := rfl

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- Invariance of homotopy-cartesianness when the right column is fixed (generic). -/
lemma hc_congr_left {A B B' D P P' : SSet.{0}} (a : A ⟶ D) (b : B ⟶ D) (b' : B' ⟶ D)
    (pa : P ⟶ A) (pb : P ⟶ B) (pa' : P' ⟶ A) (pb' : P' ⟶ B') (w : pa ≫ a = pb ≫ b)
    (w' : pa' ≫ a = pb' ≫ b') (αB : B ⟶ B') (αP : P ⟶ P') (hb : b = αB ≫ b')
    (hpa : pa = αP ≫ pa') (hpb : pb ≫ αB = αP ≫ pb') (hαB : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αB)
    (hαP : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αP) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔ IsHomotopyCartesian sSetFact a b' pa' pb' w' :=
  StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence a b pa pb w a b' pa' pb' w'
    (𝟙 A) αB (𝟙 D) αP (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, hb]) (by rw [Category.comp_id, hpa]) hpb
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hαB (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hαP

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- Invariance of homotopy-cartesianness under a map of squares by isomorphisms (generic). -/
lemma hc_congr_iso {A B D P A' B' D' P' : SSet.{0}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (a' : A' ⟶ D') (b' : B' ⟶ D') (pa' : P' ⟶ A')
    (pb' : P' ⟶ B') (w' : pa' ≫ a' = pb' ≫ b') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D')
    (αP : P ⟶ P') (wa : a ≫ αD = αA ≫ a') (wb : b ≫ αD = αB ≫ b') (hA : pa ≫ αA = αP ≫ pa')
    (hB : pb ≫ αB = αP ≫ pb') (hαA : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αA)
    (hαB : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αB) (hαD : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αD)
    (hαP : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αP) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔ IsHomotopyCartesian sSetFact a' b' pa' pb' w' :=
  StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence a b pa pb w a' b' pa' pb' w'
    αA αB αD αP wa wb hA hB hαA hαB hαD hαP

/-- **`Map(c_n, q)` is a trivial Kan fibration iff the adjoint structure square is homotopy
cartesian**, for a level fibration `q` with level-Kan target. -/
theorem cornerMap_c_iff_of_levelKan {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : levelF q)
    (hB : IsLevelKan B) (n : ℕ) :
    SSet.modelCategoryQuillen.I.rlp (cornerMap (c n) q) ↔ IsAdjSquareHC q n := by
  have hE : IsLevelKan E := isLevelKan_of_levelF q hq hB
  have hA := free_cof_initial (n + 1) PointedSSet.circle
  have hP := free_cof_initial n (𝟙_ PointedSSet.{0})
  have hc : genI.rlp.llp (c n) := cylIncl_cof (lam n) hA hP
  rw [cornerMap, cornerMap_rlpI_iff_hc (c n) hc hA q hq]
  -- the square along `λ_n`
  have hlam : ∀ X : SymmetricSpectrum, ((MapG.map (lam n).op).app X).right =
      ((MapG.map (cylRetr (lam n)).op).app X).right ≫ ((MapG.map (c n).op).app X).right := fun X => by
    rw [← mapG_comp_right, c, cylIncl_cylRetr]
  rw [← hc_congr_left ((MapG.obj (op ((freeSpectrum (n + 1)).obj PointedSSet.circle))).map q).right
    ((MapG.map (lam n).op).app B).right ((MapG.map (c n).op).app B).right
    ((MapG.map (lam n).op).app E).right
    ((MapG.obj (op ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})))).map q).right
    ((MapG.map (c n).op).app E).right ((MapG.obj (op (Cyl (lam n)))).map q).right
    (mapG_nat_right (lam n) q) (mapG_nat_right (c n) q)
    ((MapG.map (cylRetr (lam n)).op).app B).right ((MapG.map (cylRetr (lam n)).op).app E).right (hlam B) (hlam E)
    (mapG_nat_right (cylRetr (lam n)) q).symm (mapG_cylRetr_weak (lam n) hA B hB)
    (mapG_cylRetr_weak (lam n) hA E hE)]
  -- the free adjunction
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

/-- **`J`-injective maps into level-Kan spectra**: level fibrations whose adjoint structure
squares are all homotopy cartesian. -/
theorem rlp_genJ_iff_hc_of_levelKan {E B : SymmetricSpectrum} (q : E ⟶ B) (hB : IsLevelKan B) :
    J.rlp q ↔ levelF q ∧ ∀ n, IsAdjSquareHC q n := by
  rw [rlp_genJ_iff]
  exact ⟨fun h => ⟨h.1, fun n => (cornerMap_c_iff_of_levelKan q h.1 hB n).1 (h.2 n)⟩,
    fun h => ⟨h.1, fun n => (cornerMap_c_iff_of_levelKan q h.1 hB n).2 (h.2 n)⟩⟩

end StableAdams.SectionedFibrationClassification.SymStab
