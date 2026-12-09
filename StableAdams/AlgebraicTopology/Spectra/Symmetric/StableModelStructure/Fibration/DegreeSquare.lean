module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.MappingCylinderCorner
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.EnrichedAdjunctionNaturality
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum

@[expose] public section

/-!
# `J_p`-injectivity with degree squares in `Map_*(C, E_n) → Map_*(C_s, E_n)` form

* `phiG_natural`: the enriched free adjunction `Map(F_nA, E) ≅ Map_*(A, E_n)` is natural in the
  pointed variable `A` (restriction along `F_n d` ↔ precomposition with `d`).
* `IsDegSquareHC d q n`: the degree square `Map_*(B, E_n) → Map_*(A, E_n)` over
  `Map_*(B, Y_n) → Map_*(A, Y_n)` (precomposition with `d : A ⟶ B`) is homotopy cartesian;
  `isMapSquareHC_free_iff`: the mapping-space square along `F_n d` is the degree square.
* **`rlp_genJp_iff_deg_of_levelKan`**: `J_p`-injective maps into level-Kan spectra are the level
  fibrations with homotopy-cartesian adjoint structure squares and degree squares along `d_s`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

lemma J_le_Jp' (p : ℕ) : J ≤ Jp p := le_sup_left

lemma eFree_hom_app (n : ℕ) (A K : PointedSSet.{0}) :
    (eFree n A).hom.app K = (freeSmashIso n A K).hom := rfl

lemma phiG_natural_aux (n : ℕ) {A B : PointedSSet.{0}} (f : A ⟶ B) (E : SymmetricSpectrum) :
    ((adjG n A).homEquiv _ E).symm
        ((MapG.map ((freeSpectrum n).map f).op).app E ≫ (phiG n A).hom.app E) =
      ((adjG n A).homEquiv _ E).symm
        ((phiG n B).hom.app E ≫ (MonoidalClosed.pre f).app ((evSpectrum n).obj E)) := by
  rw [phiG_homEquiv, ← Category.id_comp ((MapG.map ((freeSpectrum n).map f).op).app E),
    mapAdj₂_homEquiv_symm_comp, ← phiG_homEquiv n B, Category.id_comp, adjG_homEquiv_symm,
    adjG_homEquiv_symm, eFree_hom_app, eFree_hom_app]
  exact (freeN_homEquiv_symm_pre n f E ((phiG n B).hom.app E)).symm

/-- **Naturality of `Map(F_nA, E) ≅ Map_*(A, E_n)` in the pointed variable.** -/
theorem phiG_natural (n : ℕ) {A B : PointedSSet.{0}} (f : A ⟶ B) (E : SymmetricSpectrum) :
    (MapG.map ((freeSpectrum n).map f).op).app E ≫ (phiG n A).hom.app E =
      (phiG n B).hom.app E ≫ (MonoidalClosed.pre f).app ((evSpectrum n).obj E) :=
  ((adjG n A).homEquiv _ E).symm.injective (phiG_natural_aux n f E)

section

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

lemma pre_nat_right {A B : PointedSSet.{0}} (d : A ⟶ B) {X Y : PointedSSet.{0}} (g : X ⟶ Y) :
    ((MonoidalClosed.pre d).app X ≫ (ihom A).map g) = (ihom B).map g ≫ (MonoidalClosed.pre d).app Y :=
  ((MonoidalClosed.pre d).naturality g).symm

/-- The degree square of `q` along `d : A ⟶ B` in level `n`: `Map_*(B, E_n) → Map_*(A, E_n)` over
`Map_*(B, Y_n) → Map_*(A, Y_n)` (precomposition with `d`), homotopy cartesian. -/
def IsDegSquareHC {A B : PointedSSet.{0}} (d : A ⟶ B) {E Y : SymmetricSpectrum} (q : E ⟶ Y)
    (n : ℕ) : Prop :=
  StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact
    ((ihom A).map ((evSpectrum n).map q)).right ((MonoidalClosed.pre d).app ((evSpectrum n).obj Y)).right
    ((MonoidalClosed.pre d).app ((evSpectrum n).obj E)).right ((ihom B).map ((evSpectrum n).map q)).right
    (by rw [← Under.comp_right, ← Under.comp_right, pre_nat_right])

/-- The mapping-space square along `F_n d` is the degree square in level `n`. -/
theorem isMapSquareHC_free_iff {A B : PointedSSet.{0}} (d : A ⟶ B) {E Y : SymmetricSpectrum}
    (q : E ⟶ Y) (n : ℕ) :
    IsMapSquareHC ((freeSpectrum n).map d) q ↔ IsDegSquareHC d q n := by
  have wa : ((MapG.obj (op ((freeSpectrum n).obj A))).map q).right ≫ ((phiG n A).hom.app Y).right =
      ((phiG n A).hom.app E).right ≫ ((ihom A).map ((evSpectrum n).map q)).right :=
    congrArg CommaMorphism.right ((phiG n A).hom.naturality q)
  have wb : ((MapG.map ((freeSpectrum n).map d).op).app Y).right ≫ ((phiG n A).hom.app Y).right =
      ((phiG n B).hom.app Y).right ≫ ((MonoidalClosed.pre d).app ((evSpectrum n).obj Y)).right :=
    congrArg CommaMorphism.right (phiG_natural n d Y)
  have hA : ((MapG.map ((freeSpectrum n).map d).op).app E).right ≫ ((phiG n A).hom.app E).right =
      ((phiG n B).hom.app E).right ≫ ((MonoidalClosed.pre d).app ((evSpectrum n).obj E)).right :=
    congrArg CommaMorphism.right (phiG_natural n d E)
  have hB : ((MapG.obj (op ((freeSpectrum n).obj B))).map q).right ≫ ((phiG n B).hom.app Y).right =
      ((phiG n B).hom.app E).right ≫ ((ihom B).map ((evSpectrum n).map q)).right :=
    congrArg CommaMorphism.right ((phiG n B).hom.naturality q)
  unfold IsMapSquareHC IsDegSquareHC
  exact hc_congr_iso ((MapG.obj (op ((freeSpectrum n).obj A))).map q).right
    ((MapG.map ((freeSpectrum n).map d).op).app Y).right
    ((MapG.map ((freeSpectrum n).map d).op).app E).right
    ((MapG.obj (op ((freeSpectrum n).obj B))).map q).right (mapG_nat_right _ q)
    ((ihom A).map ((evSpectrum n).map q)).right ((MonoidalClosed.pre d).app ((evSpectrum n).obj Y)).right
    ((MonoidalClosed.pre d).app ((evSpectrum n).obj E)).right ((ihom B).map ((evSpectrum n).map q)).right
    (by rw [← Under.comp_right, ← Under.comp_right, pre_nat_right])
    ((phiG n A).hom.app E).right ((phiG n B).hom.app Y).right ((phiG n A).hom.app Y).right
    ((phiG n B).hom.app E).right wa wb hA hB (weak_iso_right ((phiG n A).app E))
    (weak_iso_right ((phiG n B).app Y)) (weak_iso_right ((phiG n A).app Y))
    (weak_iso_right ((phiG n B).app E))

end

/-- **`J_p`-injective maps into level-Kan spectra, with the degree squares in mapping-space form**:
level fibrations whose adjoint structure squares are homotopy cartesian and whose degree squares
`Map_*(C, E_n) → Map_*(C_s, E_n)` over `Map_*(C, B_n) → Map_*(C_s, B_n)` (precomposition with
`d_s`, `s > 0` prime to `p`) are homotopy cartesian. -/
theorem rlp_genJp_iff_deg_of_levelKan (p : ℕ) {E B : SymmetricSpectrum} (q : E ⟶ B)
    (hB : IsLevelKan B) :
    (Jp p).rlp q ↔ (levelF q ∧ ∀ n, IsAdjSquareHC q n) ∧
      ∀ (n : ℕ) (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}), IsDegSquareHC (dPoly s.1 s.2.1) q n := by
  rw [rlp_genJp_iff_hc_of_levelKan p q hB]
  exact and_congr Iff.rfl (forall_congr' fun n => forall_congr' fun s => isMapSquareHC_free_iff _ q n)

noncomputable def isTerminal_ihom_lev_terminal (A : PointedSSet.{0}) (n : ℕ) :
    IsTerminal ((ihom A).obj ((evSpectrum n).obj (⊤_ SymmetricSpectrum))).right := by
  haveI := (freeSpectrumAdj n).rightAdjoint_preservesLimits
  haveI := Inj.plusAdj.rightAdjoint_preservesLimits
  haveI := (ihom.adjunction A).rightAdjoint_preservesLimits
  exact IsTerminal.isTerminalObj
    (evSpectrum n ⋙ ihom A ⋙ CategoryTheory.Under.forget (Δ[0] : SSet.{0}))
    (⊤_ SymmetricSpectrum) terminalIsTerminal

end StableAdams.SectionedFibrationClassification.SymStab
