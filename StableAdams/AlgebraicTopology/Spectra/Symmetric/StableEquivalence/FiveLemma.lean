module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.MapIntoOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvarianceCovariant
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.OfTrivialCofiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.SourceOfCofiberEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.CircleFiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.MappingSpacePathFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Delooping
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.FibrationFiveLemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The five lemma for `W_Ω` along maps of strict cofibre squares

For strict cofibre squares of symmetric spectra `P ⟶ E ⟶ C = E ⊔_P T` and `P' ⟶ E' ⟶ C' = E' ⊔_{P'} T'`
(`i`, `i'` level monomorphisms, `T`, `T'` terminal) and a map `(a, b, d)` of them, if `b` and `d` lie in
`W_Ω` then so does `a` (**`WOmega_of_cofiberMap`**). For an admissible `W` the restrictions `Map(i, W)`,
`Map(i', W)` are Kan fibrations with fibres `Map(C, W)`, `Map(C', W)` (cp-CofRed); the fibration five lemma
(`FibFive.bijective_base`, `FibFive.fibreMap_bijective`) makes `Map(a, W)` bijective on positive homotopy
at the base point (`mapπ_bijective_of_cofiberMap`), and the delooping/loop-square argument of cp-CofConv
moves this to every vertex and degree of `Map(a, Z)`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SymFive

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath
open StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

noncomputable section

lemma bij_of_h {X Y : SSet.{0}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y) {n : ℕ} {x : X _⦋0⦌}
    {y : Y _⦋0⦌} (h : f.app _ x = y) (hb : Function.Bijective (KanCx.mapπ (n := n) f h)) :
    Function.Bijective (KanCx.mapπ (n := n) f (rfl : f.app _ x = f.app _ x)) := by
  subst h; exact hb

lemma bij_all_of_weak {X Y : SSet.{0}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    (hf : SSetW.IsWeakEquivalence f) (x : X _⦋0⦌) (k : ℕ) :
    Function.Bijective (KanCx.mapπ (n := k) f (rfl : f.app _ x = f.app _ x)) := by
  have hkw := (SimplicialModelFunctionComplex.riouW_iff_kanW _).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).2 hf)
  cases k with
  | zero => exact FibFive.bijective_mapπ_zero_of_kanW f hkw x
  | succ k => exact hkw.2 k x

variable {P E T C P' E' T' C' : SymmetricSpectrum} {i : P ⟶ E} {t : P ⟶ T} {j : E ⟶ C} {c : T ⟶ C}
  {i' : P' ⟶ E'} {t' : P' ⟶ T'} {j' : E' ⟶ C'} {c' : T' ⟶ C'}
  (hi : levelMono i) (hi' : levelMono i') (h : IsPushout i t j c) (h' : IsPushout i' t' j' c')
  (hT : IsTerminal T) (hT' : IsTerminal T')
  (a : P ⟶ P') (b : E ⟶ E') (d : C ⟶ C') (hab : a ≫ i' = i ≫ b) (hbd : b ≫ j' = j ≫ d)

include hi hi' h h' hT hT' hab hbd in
/-- **Positive homotopy of `Map(a, W)` at the base point.** -/
theorem mapπ_bijective_of_cofiberMap (hb : WOmega b) (hd : WOmega d) (W : SymmetricSpectrum)
    (hW : IsInjectiveFibrant W) (hK : IsLevelKan W) (hΩ : IsOmegaSpectrum W) (n : ℕ) :
    have : KanComplex ((MapG.obj (op P')).obj W).right := (injLevel_mapping_complex_kan P' W hW).2
    have : KanComplex ((MapG.obj (op P)).obj W).right := (injLevel_mapping_complex_kan P W hW).2
    Function.Bijective (KanCx.mapπ (n := n + 1) ((MapG.map a.op).app W).right
      (rfl : ((MapG.map a.op).app W).right.app _ (CofRed.bp _) = _)) := by
  intro _ _
  have : KanComplex (Under.right ((spMap E').obj W)) := (injLevel_mapping_complex_kan E' W hW).2
  have : KanComplex (Under.right ((spMap E).obj W)) := (injLevel_mapping_complex_kan E W hW).2
  have : KanComplex (Under.right ((spMap C').obj W)) := (injLevel_mapping_complex_kan C' W hW).2
  have : KanComplex (Under.right ((spMap C).obj W)) := (injLevel_mapping_complex_kan C W hW).2
  have : KanComplex (Under.right ((spMap P').obj W)) := (injLevel_mapping_complex_kan P' W hW).2
  have : KanComplex (Under.right ((spMap P).obj W)) := (injLevel_mapping_complex_kan P W hW).2
  have : KanComplex ((MapG.obj (op E')).obj W).right := (injLevel_mapping_complex_kan E' W hW).2
  have : KanComplex ((MapG.obj (op E)).obj W).right := (injLevel_mapping_complex_kan E W hW).2
  have : KanComplex ((MapG.obj (op C')).obj W).right := (injLevel_mapping_complex_kan C' W hW).2
  have : KanComplex ((MapG.obj (op C)).obj W).right := (injLevel_mapping_complex_kan C W hW).2
  have := CofRed.fibration_mapPre i hi W hW
  have := CofRed.fibration_mapPre i' hi' W hW
  have hpb := CofRed.isPullback_mapPre h W
  have hpb' := CofRed.isPullback_mapPre h' W
  have hMT : IsTerminal ((MapG.obj (op T)).obj W).right :=
    mapU_initial_isTerminal (CofRed.isInitial_of_isTerminal hT) W
  have hMT' : IsTerminal ((MapG.obj (op T')).obj W).right :=
    mapU_initial_isTerminal (CofRed.isInitial_of_isTerminal hT') W
  have w : ((MapG.map b.op).app W).right ≫ ((MapG.map i.op).app W).right =
      ((MapG.map i'.op).app W).right ≫ ((MapG.map a.op).app W).right := by
    rw [← mapG_comp_right', ← mapG_comp_right', hab]
  have wC : ((MapG.map d.op).app W).right ≫ ((MapG.map j.op).app W).right =
      ((MapG.map j'.op).app W).right ≫ ((MapG.map b.op).app W).right := by
    rw [← mapG_comp_right', ← mapG_comp_right', hbd]
  let cc := CofRed.bp ((MapG.obj (op C')).obj W)
  let e := ((MapG.map j'.op).app W).right.app _ cc
  have hE : ∀ k, Function.Bijective (KanCx.mapπ (n := k) ((MapG.map b.op).app W).right
      (rfl : ((MapG.map b.op).app W).right.app _ e = _)) :=
    bij_all_of_weak _ (hb W hW hK hΩ) e
  have hΦ := FibFive.fibreMap_bijective w hpb' hMT' hpb hMT ((MapG.map d.op).app W).right wC cc
    (CofRed.bp _) (CofRed.bp _)
    (by rw [CofRed.bp_map, CofRed.bp_map, CofRed.bp_map])
    (by rw [CofRed.bp_map, CofRed.bp_map, CofRed.bp_map, CofRed.bp_map])
    (bij_all_of_weak _ (hd W hW hK hΩ) cc)
  have hB := FibFive.bijective_base w e hE hΦ n
  have hb' := bij_of_h _ _ hB
  have hpe : ((MapG.map i'.op).app W).right.app _ e = CofRed.bp _ :=
    (congrArg (((MapG.map i'.op).app W).right.app _) (CofRed.bp_map _)).trans (CofRed.bp_map _)
  rw [hpe] at hb'
  exact hb'

include hi hi' h h' hT hT' hab hbd in
/-- **The five lemma for `W_Ω` along maps of strict cofibre squares.** -/
theorem WOmega_of_cofiberMap (hb : WOmega b) (hd : WOmega d) : WOmega a := by
  intro Z hZ hK hΩ
  obtain ⟨D⟩ := nonempty_deloopData Z
  obtain ⟨hYi, hYk, hYΩ⟩ := deloopTarget_valid hK hΩ D
  obtain ⟨hBi, hBk, hBΩ⟩ := cotBd_valid hYi hYΩ
  have hSi : IsInjectiveFibrant ((Gc.obj (op PointedSSet.circle)).obj D.Yt) :=
    cot_isInjectiveFibrant _ hYi
  have hpbE := isPullback_map_cot_circle P' D.Yt
  have hpbP := isPullback_map_cot_circle P D.Yt
  have := fibration_map_cot P' hYi
  have := fibration_map_cot P hYi
  have hcE := rlp_I_map_cot_interval P' hYi
  have hcP := rlp_I_map_cot_interval P hYi
  have : KanComplex ((MapG.obj (op P')).obj ((Gc.obj (op PointedSSet.interval)).obj D.Yt)).right :=
    Milnor.kanComplex_of_rlp_I hcE
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.interval)).obj D.Yt)).right :=
    Milnor.kanComplex_of_rlp_I hcP
  have : KanComplex ((MapG.obj (op P')).obj ((Gc.obj (op bd)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P' _ hBi).2
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P _ hBi).2
  have : KanComplex ((MapG.obj (op P')).obj ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P' _ hSi).2
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P _ hSi).2
  have hTE := map_cotPt_terminal P' D.Yt
  have hTP := map_cotPt_terminal P D.Yt
  have wF := congrArg Under.Hom.right
    ((MapG.map a.op).naturality (cot D.Yt PointedSSet.circleQuotient)).symm
  have wM := congrArg Under.Hom.right ((MapG.map a.op).naturality (cot D.Yt bdι)).symm
  simp only [Under.comp_right] at wF wM
  have hfB : ∀ (n : ℕ) (τ : ((MapG.obj (op P')).obj ((Gc.obj (op ptS)).obj D.Yt)).right _⦋0⦌),
      Function.Bijective (KanCx.mapπ (n := n + 1)
        ((MapG.map a.op).app ((Gc.obj (op bd)).obj D.Yt)).right
        (rfl : _ = ((MapG.map a.op).app ((Gc.obj (op bd)).obj D.Yt)).right.app _
          (((MapG.obj (op P')).map (cot D.Yt bdc)).right.app _ τ))) := by
    intro n τ
    have hτ : ((MapG.obj (op P')).map (cot D.Yt bdc)).right.app _ τ = CofRed.bp _ := by
      rw [vertex_eq_of_isTerminal hTE τ (CofRed.bp _)]; exact CofRed.bp_map _
    rw [hτ]
    exact mapπ_bijective_of_cofiberMap hi hi' h h' hT hT' a b d hab hbd hb hd _ hBi hBk hBΩ n
  have hall := bijective_mapπ_of_loopSquares hpbE hpbP hTE hTP
    (fun n e => Milnor.subsingleton_π_of_rlp_I hcE n e)
    (fun n e => Milnor.subsingleton_π_of_rlp_I hcP n e) _ _ _ wF wM hfB
  have hkw : KanW ((MapG.map a.op).app ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right := by
    refine ⟨?_, fun n x => hall (n + 1) x⟩
    let v := CofRed.bp ((MapG.obj (op P')).obj ((Gc.obj (op PointedSSet.circle)).obj D.Yt))
    have h0 := hall 0 v
    have e1 : SSet.mapπ₀ ((MapG.map a.op).app ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right =
        Milnor.π0Equiv _ ∘ KanCx.mapπ (n := 0)
          ((MapG.map a.op).app ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right rfl ∘
          (Milnor.π0Equiv v).symm := by
      funext x
      simp only [Function.comp_apply]
      rw [Milnor.π0Equiv_naturality, Equiv.apply_symm_apply]
    rw [e1]
    exact (Milnor.π0Equiv _).bijective.comp (h0.comp (Milnor.π0Equiv v).symm.bijective)
  have hw : SSetW.IsWeakEquivalence
      ((MapG.map a.op).app ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right :=
    (SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1 ((SimplicialModelFunctionComplex.riouW_iff_kanW _).2 hkw)
  let δ : Z ⟶ (Gc.obj (op PointedSSet.circle)).obj D.Yt := deloopMap Z D
  have he : levelW δ := deloopMap_levelW hZ hK hΩ D
  have sq := congrArg Under.Hom.right ((MapG.map a.op).naturality δ)
  simp only [Under.comp_right] at sq
  have wE := injLevel_map_invariance_right P' hZ hSi δ he
  have wP := injLevel_map_invariance_right P hZ hSi δ he
  have h2 := SSetW.IsWeakEquivalence.comp wE hw
  rw [sq] at h2
  show SSetW.IsWeakEquivalence ((MapG.map a.op).app Z).right
  exact SSetW.IsWeakEquivalence.of_comp_left wP h2

end

end StableAdams.ConnectiveComplexKTheory.SymStab.SymFive
