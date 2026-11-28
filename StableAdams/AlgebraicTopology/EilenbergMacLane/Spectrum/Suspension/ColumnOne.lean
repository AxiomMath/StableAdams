module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.ShufflePrism
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.HomologyIso
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The column-one inclusion into the total complex of the suspension bicomplex

* `truncExtendIso C : truncate (C.extend e) ≅ C` for the successor embedding `e`;
* **`jCol M N : alt G_N ⟶ truncate (Tot D)`**, `v ↦ (-1)^q ι_{(1,q)} (1 ∧ v)`, a chain map;
* `rCol M N`, the retraction through `Tot D ≅ Tot Dᵗ`, the row-zero drop and the column augmentation, with
  `jCol ≫ rCol = 𝟙` (`jCol_rCol_f`); `rCol` is a quasi-isomorphism, hence so is `jCol` (`quasiIso_jCol`);
* **`jCol_shuffle`**: `jCol ≫ truncate (shuffle ≫ diag) = alt(curryMod) ≫ Ψ` (the prism chain map `psiChain`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel
open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

open ComplexShape in
/-- `truncate (C.extend e) ≅ C`. -/
def truncExtendIso (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    ChainComplex.truncate.obj (C.extend (embeddingDownNatAdd 1)) ≅ C :=
  HomologicalComplex.Hom.isoOfComponents (fun q => C.extendXIso (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 q))
    (by
      rintro i j (rfl : j + 1 = i)
      change (C.extendXIso (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 (j + 1))).hom ≫ C.d (j + 1) j =
        (C.extend (embeddingDownNatAdd 1)).d (j + 1 + 1) (j + 1) ≫ (C.extendXIso (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 j)).hom
      rw [C.extend_d_eq (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 (j + 1)) (embeddingDownNatAdd_f 1 j)]
      simp)

variable (M : Type) [AddCommGroup M] (N : ℕ)

/-- The inverse of the unit, as a map of complexes `alt G_N ⟶ (susD).X 1`. -/
abbrev inclAlt : susE M N ⟶ (susD M N).X 1 := (alternatingFaceMapComplex _).map (inv (susUnit M N))

theorem ι_d_col_one (q : ℕ) :
    (susD M N).ιTotal (ComplexShape.down ℕ) 1 (q + 1) (q + 1 + 1) (by simp; omega) ≫
        ((susD M N).total (ComplexShape.down ℕ)).d (q + 1 + 1) (q + 1) =
      -(((susD M N).X 1).d (q + 1) q ≫ (susD M N).ιTotal (ComplexShape.down ℕ) 1 q (q + 1) (by simp; omega)) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq (susD M N) (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 1 0 by simp) (q + 1)
      (q + 1) (by simp)]
  rw [HomologicalComplex₂.d₂_eq (susD M N) (ComplexShape.down ℕ) 1 (show (ComplexShape.down ℕ).Rel (q + 1) q by simp)
      (q + 1) (by simp; omega)]
  have hz : ((susD M N).d 1 0).f (q + 1) = 0 := (isZero_susBis_zero M N (op ⦋q + 1⦌)).eq_of_tgt _ _
  rw [hz, zero_comp, smul_zero, zero_add]
  simp [ComplexShape.ε₂, ComplexShape.ε]

/-- **The column-one inclusion** `v ↦ (-1)^q ι_{(1,q)} (1 ∧ v)`. -/
def jCol : susE M N ⟶ ChainComplex.truncate.obj ((susD M N).total (ComplexShape.down ℕ)) where
  f q := ((-1 : ℤ) ^ q) • ((inclAlt M N).f q ≫ (susD M N).ιTotal (ComplexShape.down ℕ) 1 q (q + 1) (by simp; omega))
  comm' i j h := by
    obtain rfl : i = j + 1 := h.symm
    change (((-1 : ℤ) ^ (j + 1)) • ((inclAlt M N).f (j + 1) ≫ (susD M N).ιTotal (ComplexShape.down ℕ) 1 (j + 1)
        (j + 1 + 1) (by simp; omega))) ≫ ((susD M N).total (ComplexShape.down ℕ)).d (j + 1 + 1) (j + 1) =
      (susE M N).d (j + 1) j ≫ (((-1 : ℤ) ^ j) • ((inclAlt M N).f j ≫ (susD M N).ιTotal (ComplexShape.down ℕ) 1 j
        (j + 1) (by simp; omega)))
    rw [Preadditive.zsmul_comp, Category.assoc, ι_d_col_one, Preadditive.comp_zsmul, Preadditive.comp_neg,
      ← Category.assoc, (inclAlt M N).comm (j + 1) j, Category.assoc, pow_succ, mul_neg, mul_one, neg_smul,
      smul_neg, neg_neg]

/-- The augmentation of the remaining columns. -/
abbrev susAugTot := (susD' M N).totalAugmentation ((susAug M N).f 0 ≫
      (HomologicalComplex.singleObjXSelf _ 0 (susE M N)).hom)
      (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom (susD' M N) (susAug M N))

/-- **The retraction of the column-one inclusion.** -/
def rCol : ChainComplex.truncate.obj ((susD M N).total (ComplexShape.down ℕ)) ⟶ susE M N :=
  ChainComplex.truncate.map ((HomologicalComplex₂.totalFlipIso (susD M N) (ComplexShape.down ℕ)).inv ≫
      HomologicalComplex₂.dropRowZero (susK M N)) ≫
    (truncExtendIso ((HomologicalComplex₂.rowsSucc (susK M N)).total (ComplexShape.down ℕ))).hom ≫
    (HomologicalComplex₂.totalFlipIso (susD' M N) (ComplexShape.down ℕ)).hom ≫ susAugTot M N

theorem inclAlt_susAug0 : inclAlt M N ≫ susAug0 M N = 𝟙 _ := by
  rw [inclAlt, susAug0, ← Functor.map_comp, IsIso.inv_hom_id]
  exact CategoryTheory.Functor.map_id _ _

theorem inclAlt_susAug0_f (q : ℕ) : (inclAlt M N).f q ≫ (susAug0 M N).f q = 𝟙 _ := by
  exact congrArg (fun φ => HomologicalComplex.Hom.f φ q) (inclAlt_susAug0 M N)

theorem aug_f (q : ℕ) : ((susAug M N).f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 (susE M N)).hom).f q =
    (susAug0 M N).f q := by
  rw [susAug, HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem jCol_rCol_f (q : ℕ) : (jCol M N).f q ≫ (rCol M N).f q = 𝟙 _ := by
  have e1 := HomologicalComplex₂.ιTotal_totalFlipIso_f_inv (susD M N) (ComplexShape.down ℕ)
    1 q (q + 1) (by simp; omega)
  have e2 := HomologicalComplex₂.ιTotal_dropRowZero_f_succ (susK M N) q 0 q (by simp)
  have e3 := HomologicalComplex₂.ιTotal_totalFlipIso_f_hom (susD' M N) (ComplexShape.down ℕ) 0 q q (by simp)
  have e4 := HomologicalComplex₂.ιTotal_totalAugmentation_f_zero (susD' M N)
    ((susAug M N).f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 (susE M N)).hom)
    (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom (susD' M N) (susAug M N)) q
  change (((-1 : ℤ) ^ q) • ((inclAlt M N).f q ≫ (susD M N).ιTotal (ComplexShape.down ℕ) 1 q (q + 1) (by simp; omega))) ≫
    ((HomologicalComplex₂.totalFlipIso (susD M N) (ComplexShape.down ℕ)).inv.f (q + 1) ≫
      (HomologicalComplex₂.dropRowZero (susK M N)).f (q + 1)) ≫
    (((HomologicalComplex₂.rowsSucc (susK M N)).total (ComplexShape.down ℕ)).extendXIso
        (ComplexShape.embeddingDownNatAdd 1) (ComplexShape.embeddingDownNatAdd_f 1 q)).hom ≫
    (HomologicalComplex₂.totalFlipIso (susD' M N) (ComplexShape.down ℕ)).hom.f q ≫ (susAugTot M N).f q = 𝟙 _
  simp only [Linear.smul_comp, Category.assoc]
  rw [reassoc_of% e1]
  erw [Linear.units_smul_comp, Linear.comp_units_smul]
  erw [reassoc_of% e2]
  rw [Iso.inv_hom_id_assoc]
  erw [reassoc_of% e3]
  erw [Linear.units_smul_comp, Linear.comp_units_smul]
  erw [e4]
  erw [aug_f, inclAlt_susAug0_f]
  change ((-1 : ℤ) ^ q) • (ComplexShape.down ℕ).ε (1 * q) • (ComplexShape.down ℕ).ε (0 * q) • 𝟙 _ = _
  rw [one_mul, zero_mul, ComplexShape.ε_zero, one_smul, ComplexShape.ε_down_ℕ, Units.smul_def, smul_smul]
  push_cast
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-! ### Quasi-isomorphisms -/

instance quasiIso_rCol : QuasiIso (rCol M N) := by
  unfold rCol
  haveI : IsIso (ChainComplex.truncate.map ((HomologicalComplex₂.totalFlipIso (susD M N) (ComplexShape.down ℕ)).inv ≫
      HomologicalComplex₂.dropRowZero (susK M N))) := Functor.map_isIso _ _
  have h1 : QuasiIso (ChainComplex.truncate.map ((HomologicalComplex₂.totalFlipIso (susD M N) (ComplexShape.down ℕ)).inv ≫
      HomologicalComplex₂.dropRowZero (susK M N))) := quasiIso_of_isIso _
  have h2 : QuasiIso (susAugTot M N) := quasiIso_susTotalAug M N
  have h3 : QuasiIso (HomologicalComplex₂.totalFlipIso (susD' M N) (ComplexShape.down ℕ)).hom := quasiIso_of_isIso _
  have h4 : QuasiIso (truncExtendIso ((HomologicalComplex₂.rowsSucc (susK M N)).total (ComplexShape.down ℕ))).hom :=
    quasiIso_of_isIso _
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h1
    (@quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h4 (@quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h3 h2))

instance quasiIso_jCol : QuasiIso (jCol M N) := by
  have h : jCol M N ≫ rCol M N = 𝟙 _ := by
    ext q : 1
    exact jCol_rCol_f M N q
  have : QuasiIso (jCol M N ≫ rCol M N) := by rw [h]; infer_instance
  exact quasiIso_of_comp_right (jCol M N) (rCol M N)

/-! ### The shuffle of the column-one inclusion -/

theorem inv_susUnit_apply (q : ℕ) (v : Vec M ((sphere N).obj (op ⦋q⦌))) :
    ((inv (susUnit M N)).app (op ⦋q⦌)).hom v = incl1 _ v := by
  have h := unitFun_incl1 (M := M) ((sphere N).obj (op ⦋q⦌)) v
  have h2 : ((susUnit M N).app (op ⦋q⦌)).hom (incl1 _ v) = v := h
  have h3 : ((inv (susUnit M N)).app (op ⦋q⦌)).hom (((susUnit M N).app (op ⦋q⦌)).hom (incl1 _ v)) = incl1 _ v := by
    change ((susUnit M N).app (op ⦋q⦌) ≫ (inv (susUnit M N)).app (op ⦋q⦌)).hom (incl1 _ v) = _
    rw [← NatTrans.comp_app, IsIso.hom_inv_id]
    rfl
  rw [h2] at h3
  exact h3

theorem ι_shuffleMap_one (q : ℕ) :
    (susD M N).ιTotal (ComplexShape.down ℕ) 1 q (q + 1) (by simp; omega) ≫ (shuffleMap (susBis M N)).f (q + 1) =
      ezOne (susBis M N) q := by
  rw [← ezComponent_one]
  exact (susD M N).ι_totalDesc _ _ _ _

/-- **The column-one inclusion followed by the shuffle map is the prism of the curried structure map.** -/
theorem jCol_shuffle :
    jCol M N ≫ ChainComplex.truncate.map (shuffleMap (susBis M N) ≫
        (alternatingFaceMapComplex _).map (susBisDiagIso M N).hom) =
      (alternatingFaceMapComplex _).map (curryMod M N) ≫ psiChain M (N + 1) := by
  ext q : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  have e : ∀ x, ((shuffleMap (susBis M N)).f (q + 1)).hom
      (((susD M N).ιTotal (ComplexShape.down ℕ) 1 q (q + 1) (by simp; omega)).hom x) = (ezOne (susBis M N) q).hom x :=
    fun x => congrArg (fun φ => ModuleCat.Hom.hom φ x) (ι_shuffleMap_one M N q)
  change (((alternatingFaceMapComplex _).map (susBisDiagIso M N).hom).f (q + 1)).hom
      (((shuffleMap (susBis M N)).f (q + 1)).hom (((-1 : ℤ) ^ q) •
        ((susD M N).ιTotal (ComplexShape.down ℕ) 1 q (q + 1) (by simp; omega)).hom (((inclAlt M N).f q).hom v))) =
    ((-1 : ℤ) ^ q) • psiFun ((curryHom M N (op ⦋q⦌)) v)
  erw [map_zsmul, map_zsmul, e]
  congr 1
  change (ezOne (susBis M N) q).hom (((inv (susUnit M N)).app (op ⦋q⦌)).hom v) = _
  exact (congrArg (ezOne (susBis M N) q).hom (inv_susUnit_apply M N q v)).trans (ezOne_susBis (M := M) N q v)

end StableAdams.ConnectiveComplexKTheory.HZ
