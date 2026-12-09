module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.LineAction
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.SpecialAllRankFibers
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WithRankZeroSpecial
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.Grouplike
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.Pi0
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.SequentialHomologyTransfer
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.H0Naturality
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.StableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential homology datum for `kLocVToS 𝒫_p`: the commutations, and degree zero

Vertex `v₀ = vMay uContPermCat uLine` of `KGeom(𝟏)` (the line), `v = η_K(v₀)` of `kLocV 𝒫_p (𝟏)`.

* **`isIso_H0_of_bijective`**: a map bijective on `π₀` is an isomorphism on `H₀(−; ℤ)`
  (`homology₀Iso_naturality`);
* **`seq_hφ`**, **`seq_hψ`**, **`seq_hu`**, **`seq_huφ`**: the four commutations of the units `η_K`, `η_S`, the
  comparison `kLocVToS` and the fold actions (`actH_natural`, strict `kLocVToS_unit`,
  `unitOne_vMay`);
* **`seqData_kLocVToS_zero`**: the degree-zero `SeqData` for `φ = kLocVToS (pUFunctor p)` at `v`, transported from
  `seqData_act_line 0` along the two units, which are isomorphisms on `H₀`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ArithmeticFractureSquare.ModP

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-- **A map bijective on components is an isomorphism on `H₀`.** -/
theorem isIso_H0_of_bijective {X Y : SSet.{0}} (f : X ⟶ Y) (hb : Function.Bijective (SSet.mapπ₀ f)) :
    IsIso (SSet.homologyMap f Zc 0) := by
  let e := Equiv.ofBijective _ hb
  have hm : Sigma.map' (SSet.mapπ₀ f) (fun _ => 𝟙 Zc) = (Sigma.reindex e (fun _ => Zc)).hom := by
    refine Sigma.hom_ext _ _ fun b => ?_
    rw [Sigma.ι_comp_map']
    erw [Sigma.ι_reindex_hom]
    exact Category.id_comp _
  have h := homology₀Iso_naturality Zc f
  have h2 : SSet.homologyMap f Zc 0 = (X.homology₀Iso Zc).hom ≫ (Sigma.reindex e (fun _ => Zc)).hom ≫
      (Y.homology₀Iso Zc).inv := by
    rw [← hm, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h2]
  infer_instance

variable (p : ℕ) [Fact p.Prime]

/-- The source unit `η_K : KGeom ⟶ kLocV 𝒫_p`. -/
abbrev uK : KGeom ⟶ kLocV (pUFunctor p) := locUnitV rankHom (varthetaNat p)
/-- The target unit `η_S : sGamma ⟶ sLocV 𝒫_p`. -/
abbrev uS : sGamma ⟶ sLocV (pUFunctor p) := locUnitV sRank (varthetaNat p)

/-- The line vertex of `KGeom(𝟏)`. -/
abbrev v₀ : (PtSSet.toSSet.obj (KGeom.obj.obj (FinPt.of 1))) _⦋0⦌ := vMay uContPermCat uLine
/-- Its image in `kLocV 𝒫_p (𝟏)`. -/
abbrev vL : (PtSSet.toSSet.obj ((kLocV (pUFunctor p)).obj.obj (FinPt.of 1))) _⦋0⦌ :=
  (PtSSet.toSSet.map ((uK p).hom.app (FinPt.of 1))).app _ v₀

/-- `H_q` of a Γ-map at `𝟏`. -/
abbrev H1 {A B : GammaSpace.{0}} (φ : A ⟶ B) (q : ℕ) := SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) Zc q

lemma vertex_square : (PtSSet.toSSet.map ((uS p).hom.app (FinPt.of 1))).app _ (vMay sContPermCat sLine) =
    (PtSSet.toSSet.map ((kLocVToS (pUFunctor p)).hom.app (FinPt.of 1))).app _ (vL p) := by
  rw [← unitOne_vMay]
  have e := congrArg (fun ψ : KGeom ⟶ sLocV (pUFunctor p) =>
    (PtSSet.toSSet.map (ψ.hom.app (FinPt.of 1))).app _ v₀) (kLocVToS_unit (varthetaNat p))
  exact e

theorem seq_hφ (q : ℕ) : (H1 (uK p) q).hom ∘ₗ (actH KGeom KGeom_isSpecial v₀ q).hom =
    (actH _ (isSpecial_kLocV_pU p) (vL p) q).hom ∘ₗ (H1 (uK p) q).hom :=
  congrArg ModuleCat.Hom.hom (actH_natural KGeom_isSpecial (isSpecial_kLocV_pU p) (uK p) v₀ q)

theorem seq_hψ (q : ℕ) : (H1 (uS p) q).hom ∘ₗ (actH sGamma sGamma_isSpecial (vMay sContPermCat sLine) q).hom =
    (actH _ (isSpecial_sLocV_pU p)
      ((PtSSet.toSSet.map ((kLocVToS (pUFunctor p)).hom.app (FinPt.of 1))).app _ (vL p)) q).hom ∘ₗ
        (H1 (uS p) q).hom := by
  rw [← vertex_square]
  exact congrArg ModuleCat.Hom.hom (actH_natural sGamma_isSpecial (isSpecial_sLocV_pU p) (uS p) _ q)

lemma H1_comp {A B C : GammaSpace.{0}} (f : A ⟶ B) (g : B ⟶ C) (q : ℕ) : H1 (f ≫ g) q = H1 f q ≫ H1 g q := by
  show SSet.homologyMap (PtSSet.toSSet.map (f.hom.app _ ≫ g.hom.app _)) Zc q = _
  rw [Functor.map_comp, SSet.homologyMap_comp]

theorem seq_hu (q : ℕ) : (H1 (kLocVToS (pUFunctor p)) q).hom ∘ₗ (H1 (uK p) q).hom =
    (H1 (uS p) q).hom ∘ₗ (H1 unitΓ q).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← H1_comp, ← H1_comp, kLocVToS_unit]

theorem seq_huφ (q : ℕ) : (H1 (kLocVToS (pUFunctor p)) q).hom ∘ₗ (actH _ (isSpecial_kLocV_pU p) (vL p) q).hom =
    (actH _ (isSpecial_sLocV_pU p)
      ((PtSSet.toSSet.map ((kLocVToS (pUFunctor p)).hom.app (FinPt.of 1))).app _ (vL p)) q).hom ∘ₗ
        (H1 (kLocVToS (pUFunctor p)) q).hom :=
  congrArg ModuleCat.Hom.hom
    (actH_natural (isSpecial_kLocV_pU p) (isSpecial_sLocV_pU p) (kLocVToS (pUFunctor p)) (vL p) q)

/-- **Degree-zero `SeqData` for the actual corrected comparison.** -/
theorem seqData_kLocVToS_zero :
    SeqData (actH _ (isSpecial_kLocV_pU p) (vL p) 0).hom
      (actH _ (isSpecial_sLocV_pU p)
        ((PtSSet.toSSet.map ((kLocVToS (pUFunctor p)).hom.app (FinPt.of 1))).app _ (vL p)) 0).hom
      (H1 (kLocVToS (pUFunctor p)) 0).hom := by
  have iK := isIso_H0_of_bijective _ (bijective_pi0_kUnitV_pU p)
  have iS := isIso_H0_of_bijective _ (bijective_pi0_sUnitV_pU p)
  exact seqData_of_iso _ _ (seq_hφ p 0) (seq_hψ p 0) (seq_hu p 0) (seq_huφ p 0)
    ((ConcreteCategory.isIso_iff_bijective _).1 iK) ((ConcreteCategory.isIso_iff_bijective _).1 iS)
    (seqData_act_line 0)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
