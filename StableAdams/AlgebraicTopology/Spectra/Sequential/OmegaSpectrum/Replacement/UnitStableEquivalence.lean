module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.CounitLoop
public import Mathlib.Algebra.Category.Grp.Colimits
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.AdjointStructureIso
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unit `E → Q E` is a stable homotopy isomorphism

For every integer `q`, the actual spectrum
map `η : E → Q E` (`Spectrum.qUnitHom`) induces an isomorphism of the sequential colimit groups
`π_q^{seq} E → π_q^{seq} Q E` (`Spectrum.stableHomotopyGroup`, `Spectrum.stableHomotopyGroupMap`).

The proof is a double-colimit argument, organized on representatives:

* a class at stage `j` of `π_r |Q Eₙ|` is represented by `z ∈ π_r |Sing Ωʲ |E_{n+j}||`;
  `Λ = (shift) ∘ (e ∘ |βₙ|)_*` moves it to stage `j - 1` one level up
  (`lam`), and at stage `0` the counit gives a class of `π_r |Eₙ|`; this defines the stable class
  `Dst j k z ∈ π_q^{seq} E`;
* the suspension of `Q E` on a stage-`(j+1)` class is the stage-`j` class of `Λ z`
  (`suspMap_qSpectrum_ι_succ`), so `η_*` sends `Dst j k z` to the class of `z` (`stage_class`);
* the stage transitions `t_{n,j}` are compatible with `Dst` (`Dst_qTrans`), using the exact
  counit–loop identity `Ω ε ∘ e ∘ |ν| = ε` (`counit_loop_identity`);
* the colimit `π_r |Q Eₙ| = colim_j π_r |A_{n,j}|` statements (`exists_stage_rep`,
  `exists_stage_eq`) and the `Ω`-spectrum property of `Q E` (bijective suspensions of `Q E`) give
  surjectivity and injectivity.

No transition is assumed injective and no converse stable-detection theorem is used.
-/

open CategoryTheory Limits Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

noncomputable section

open RealizationPiZero PtSSet PtTop Spectrum LoopComparison PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

/-! ### Loop shift and suspension maps on `hπ` -/

/-- The loop shift `π_{k+1}(Ω W) → π_{k+2}(W)`, `γ ↦ (x, u) ↦ γ(x)(u)`. -/
def lshift (k : ℕ) (W : PtTop.{u}) : hπ (k + 1) (PtTop.loop W) → hπ (k + 2) W :=
  loopShiftMulEquiv k W.pt

lemma lshift_natural (k : ℕ) {W W' : PtTop.{u}} (g : W ⟶ W') (a : hπ (k + 1) (PtTop.loop W)) :
    lshift k W' (hπMap (k + 1) (PtTop.loopMap g) a) = hπMap (k + 2) g (lshift k W a) :=
  loopShiftMulEquiv_natural k g.f g.map_pt a

lemma suspMap_eq_lshift (F : Spectrum.{u}) (n k : ℕ) (a : hπ (k + 1) (F.realPt n)) :
    F.suspMap n (k + 1) a = lshift k (F.realPt (n + 1)) (hπMap (k + 1) (F.alphaHom n) a) := by
  rw [RelativeCategoryHammocks.suspMap_eq]
  rfl

/-- `αₙ` of `Q E` is `e_{Q Eₙ₊₁} ∘ |βₙ|` as a pointed map. -/
lemma alphaHom_qSpectrum (E : Spectrum.{u}) (n : ℕ) :
    E.qSpectrum.alphaHom n = rmap (E.qStructAdj n) ≫ ev (E.qLevel (n + 1)) := by
  apply PtTop.hom_ext
  change E.qSpectrum.realAdjoint n = _
  rw [realAdjoint_eq_kanLoopEval_comp]
  change (TwoSidedNerveBarComparison.kanLoopEval (E.qLevel (n + 1))).comp
    (SSet.toTop.map (toSSet.map (PtSSet.curryEquiv (E.qσ n)))).hom = _
  rw [curryEquiv_qσ]
  rfl

/-! ### The stage maps `Λ` -/

section Stage

variable (E : Spectrum.{u})

/-- The stage-`(j+1)` component of `βₙ`. -/
lemma ι_succ_qStructAdj (n j : ℕ) :
    colimit.ι (E.qDiagram n) (j + 1) ≫ E.qStructAdj n =
      E.betaTermHom n j ≫ PtSSet.mapObjMap (colimit.ι (E.qDiagram (n + 1)) j) := by
  have h1 : colimit.ι (E.qDiagram n) (j + 1) ≫ inv (colimit.pre (E.qDiagram n) shiftFunctor) =
      colimit.ι (shiftFunctor ⋙ E.qDiagram n) j := by
    rw [IsIso.comp_inv_eq, colimit.ι_pre]
    rfl
  have h3 : colimit.ι (shiftFunctor ⋙ E.qDiagram n) j ≫ colimMap (E.betaNat n) ≫
      colimit.post (E.qDiagram (n + 1)) (PtSSet.mapFunctor ptCircle) =
      E.betaTermHom n j ≫ PtSSet.mapObjMap (colimit.ι (E.qDiagram (n + 1)) j) := by
    rw [ι_colimMap_assoc, colimit.ι_post]
    rfl
  refine (congrArg (colimit.ι (E.qDiagram n) (j + 1) ≫ ·) (E.qStructAdj_eq n)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ colimMap (E.betaNat n) ≫
    colimit.post (E.qDiagram (n + 1)) (PtSSet.mapFunctor ptCircle)) h1).trans h3

/-- `rmap (Ωₛ g) ≫ e = e ≫ Ω |g|`, in the form used below. -/
noncomputable def lamMap (m j : ℕ) :
    rp (E.qTerm m (j + 1)) ⟶ PtTop.loop (rp (E.qTerm (m + 1) j)) :=
  rmap (E.betaTermHom m j) ≫ ev (E.qTerm (m + 1) j)

/-- `Λ : π_{k+1} |A_{m,j+1}| → π_{k+2} |A_{m+1,j}|`. -/
def lam (m j k : ℕ) (z : hπ (k + 1) (rp (E.qTerm m (j + 1)))) :
    hπ (k + 2) (rp (E.qTerm (m + 1) j)) :=
  lshift k _ (hπMap (k + 1) (lamMap E m j) z)

/-- The realized adjoint of `Q E` on stage `j + 1`. -/
lemma rmap_ι_succ_alphaHom (n j : ℕ) :
    rmap (colimit.ι (E.qDiagram n) (j + 1)) ≫ E.qSpectrum.alphaHom n =
      lamMap E n j ≫ PtTop.loopMap (rmap (colimit.ι (E.qDiagram (n + 1)) j)) := by
  refine (congrArg (rmap (colimit.ι (E.qDiagram n) (j + 1)) ≫ ·)
    (alphaHom_qSpectrum E n)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ev (E.qLevel (n + 1))) (rmap_comp _ _).symm).trans ?_
  refine (congrArg (fun g => rmap g ≫ ev (E.qLevel (n + 1))) (ι_succ_qStructAdj E n j)).trans ?_
  refine (congrArg (· ≫ ev (E.qLevel (n + 1))) (rmap_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (rmap (E.betaTermHom n j) ≫ ·) (ev_natural _)).trans ?_
  exact (Category.assoc _ _ _).symm

/-- **The suspension of `Q E` on a stage-`(j+1)` class is the stage-`j` class of `Λ z`.** -/
theorem suspMap_qSpectrum_ι_succ (n j k : ℕ) (z : hπ (k + 1) (rp (E.qTerm n (j + 1)))) :
    E.qSpectrum.suspMap n (k + 1) (hπMap (k + 1) (rmap (colimit.ι (E.qDiagram n) (j + 1))) z) =
      hπMap (k + 2) (rmap (colimit.ι (E.qDiagram (n + 1)) j)) (lam E n j k z) := by
  refine (suspMap_eq_lshift E.qSpectrum n k _).trans ?_
  refine (congrArg (lshift k _) ((hπMap_comp (k + 1) _ _ z).symm.trans
    ((hπMap_congr (k + 1) (rmap_ι_succ_alphaHom E n j) z).trans (hπMap_comp (k + 1) _ _ z)))).trans ?_
  exact lshift_natural k _ _

lemma betaTermHom_zero (m : ℕ) : E.betaTermHom m 0 = nu (E.realPt (m + 1)) := by
  unfold betaTermHom bLoop castB
  refine (congrArg (_ ≫ ·) ((PtSSet.mapFunctor ptCircle).map_id _)).trans ?_
  refine (Category.comp_id _).trans ?_
  exact Category.id_comp _

/-- The stage-`0` transition is the realized adjoint after the counits. -/
lemma rmap_qTrans_zero_lamMap (m : ℕ) :
    rmap (E.qTrans m 0) ≫ lamMap E m 0 ≫ PtTop.loopMap (epsP (E.realPt (m + 1))) =
      epsP (E.realPt m) ≫ E.alphaHom m := by
  have h := counit_loop_identity (E.realPt (m + 1))
  refine (congrArg (fun g => rmap (E.qTrans m 0) ≫ (rmap g ≫ ev (E.qTerm (m + 1) 0)) ≫
    PtTop.loopMap (epsP (E.realPt (m + 1)))) (betaTermHom_zero E m)).trans ?_
  refine (congrArg (rmap (E.qTrans m 0) ≫ ·) ((Category.assoc _ _ _).trans h)).trans ?_
  exact rmap_singMap_epsP (E.alphaHom m)

/-- Naturality of `Λ` in the stage transitions. -/
lemma rmap_qTrans_lamMap (m j : ℕ) :
    rmap (E.qTrans m (j + 1)) ≫ lamMap E m (j + 1) =
      lamMap E m j ≫ PtTop.loopMap (rmap (E.qTrans (m + 1) j)) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ev (E.qTerm (m + 1) (j + 1))) (rmap_comp _ _).symm).trans ?_
  refine (congrArg (fun g => rmap g ≫ ev (E.qTerm (m + 1) (j + 1)))
    (E.betaTermHom_naturality m j)).trans ?_
  refine (congrArg (· ≫ ev (E.qTerm (m + 1) (j + 1))) (rmap_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (rmap (E.betaTermHom m j) ≫ ·) (ev_natural _)).trans ?_
  exact (Category.assoc _ _ _).symm

lemma lam_qTrans (m j k : ℕ) (z : hπ (k + 1) (rp (E.qTerm m (j + 1)))) :
    lam E m (j + 1) k (hπMap (k + 1) (rmap (E.qTrans m (j + 1))) z) =
      hπMap (k + 2) (rmap (E.qTrans (m + 1) j)) (lam E m j k z) := by
  refine (congrArg (lshift k _) ((hπMap_comp (k + 1) _ _ z).symm.trans
    ((hπMap_congr (k + 1) (rmap_qTrans_lamMap E m j) z).trans (hπMap_comp (k + 1) _ _ z)))).trans ?_
  exact lshift_natural k _ _

lemma epsP_lam_qTrans_zero (m k : ℕ) (z : hπ (k + 1) (rp (E.qTerm m 0))) :
    hπMap (k + 2) (epsP (E.realPt (m + 1))) (lam E m 0 k (hπMap (k + 1) (rmap (E.qTrans m 0)) z)) =
      E.suspMap m (k + 1) (hπMap (k + 1) (epsP (E.realPt m)) z) := by
  refine (lshift_natural k (epsP (E.realPt (m + 1))) _).symm.trans ?_
  refine Eq.trans ?_ (suspMap_eq_lshift E m k _).symm
  refine congrArg (lshift k _) ?_
  refine (hπMap_comp (k + 1) _ _ _).symm.trans ?_
  refine (hπMap_comp (k + 1) _ _ z).symm.trans ?_
  refine Eq.trans ?_ (hπMap_comp (k + 1) _ _ z)
  refine hπMap_congr (k + 1) ?_ z
  exact (Category.assoc _ _ _).trans (rmap_qTrans_zero_lamMap E m)

end Stage

/-! ### Counit and unit on homotopy groups -/

lemma hπMap_epsP_bijective (r : ℕ) (W : PtTop.{u}) :
    Function.Bijective (hπMap (r + 1) (epsP W)) :=
  (RelativeCategoryHammocks.LoopWeak.bijective_hgMap_iff _ _).2
    ((KanQuillen.isWeakHomotopyEquivalence_counit W.X).2 r _)

lemma unitPt_eq_uK (E : Spectrum.{u}) (n : ℕ) : E.unitPt n = uK (E.E n) := rfl

/-- `η_* ∘ ε_* = id` on `π_{r+1} |Sing |Eₙ||`. -/
lemma hπMap_unitPt_epsP (E : Spectrum.{u}) (n r : ℕ) (z : hπ (r + 1) (rp (sing (E.realPt n)))) :
    hπMap (r + 1) (rmap (E.unitPt n)) (hπMap (r + 1) (epsP (E.realPt n)) z) = z := by
  apply (hπMap_epsP_bijective r (E.realPt n)).1
  rw [← hπMap_comp, unitPt_eq_uK]
  erw [rmap_uK_epsP]
  exact hπMap_id _ _ _

/-- `ε_* ∘ η_* = id` on `π_r |Eₙ|`. -/
lemma hπMap_epsP_unitPt (E : Spectrum.{u}) (n r : ℕ) (x : hπ r (E.realPt n)) :
    hπMap r (epsP (E.realPt n)) (hπMap r (rmap (E.unitPt n)) x) = x :=
  (hπMap_comp r (rmap (E.unitPt n)) (epsP (E.realPt n)) x).symm.trans
    ((hπMap_congr r (rmap_uK_epsP (E.E n)) x).trans (hπMap_id r _ x))

lemma rmap_id' (K : PtSSet.{u}) : rmap (𝟙 K) = 𝟙 (rp K) := by
  apply PtTop.hom_ext
  change (SSet.toTop.map (toSSet.map (𝟙 K))).hom = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma qUnit_eq (E : Spectrum.{u}) (n : ℕ) :
    E.qUnit n = E.unitPt n ≫ colimit.ι (E.qDiagram n) 0 := by
  unfold qUnit
  exact congrArg (E.unitPt n ≫ ·) (Category.id_comp _)

lemma realMap_qUnitHom (E : Spectrum.{u}) (n : ℕ) :
    realMap E.qUnitHom n = rmap (E.unitPt n) ≫ rmap (colimit.ι (E.qDiagram n) 0) :=
  (congrArg rmap (qUnit_eq E n)).trans (rmap_comp _ _)

/-! ### Stable classes -/

section Stable

variable (E : Spectrum.{u}) (q : ℤ)

/-- The class of `x ∈ π_{s₀+k+2} |F_{n₀+k}|` in `π_q^{seq} F`. -/
noncomputable def ιS (F : Spectrum.{u}) (k : ℕ)
    (x : hπ (stableS0 q + k + 2) (F.realPt (stableN0 q + k))) : F.stableHomotopyGroup q :=
  colimit.ι (F.stableDiagram q) k (Additive.ofMul x)

lemma ιS_succ (F : Spectrum.{u}) (k : ℕ)
    (x : hπ (stableS0 q + k + 2) (F.realPt (stableN0 q + k))) :
    ιS q F (k + 1) (F.suspMap (stableN0 q + k) (stableS0 q + k + 2) x) = ιS q F k x := by
  have hw := ConcreteCategory.congr_hom
    (colimit.w (F.stableDiagram q) (homOfLE (Nat.le_add_right k 1))) (Additive.ofMul x)
  have e : (F.stableDiagram q).map (homOfLE (Nat.le_add_right k 1)) (Additive.ofMul x) =
      Additive.ofMul (F.suspMap (stableN0 q + k) (stableS0 q + k + 2) x) := by
    rw [stableDiagram_map_succ]
    rfl
  exact (congrArg (colimit.ι (F.stableDiagram q) (k + 1)) e).symm.trans hw

lemma stableHomotopyGroupMap_ιS {F F' : Spectrum.{u}} (f : F ⟶ F') (k : ℕ)
    (x : hπ (stableS0 q + k + 2) (F.realPt (stableN0 q + k))) :
    stableHomotopyGroupMap f q (ιS q F k x) = ιS q F' k (hπMap _ (realMap f (stableN0 q + k)) x) := by
  exact ConcreteCategory.congr_hom (ι_colimMap (stableDiagramMap f q) k) (Additive.ofMul x)

/-- **The stable class of a stage representative**: `Dst j k z ∈ π_q^{seq} E` for
`z ∈ π_{s₀+k+2} |Sing Ωʲ |E_{n₀+k+j}||`. -/
def Dst (j k : ℕ) (z : hπ (stableS0 q + k + 2) (rp (E.qTerm (stableN0 q + k) j))) :
    E.stableHomotopyGroup q :=
  match j, k, z with
  | 0, k, z => ιS q E k (hπMap _ (epsP (E.realPt (stableN0 q + k))) z)
  | j + 1, k, z => Dst j (k + 1) (lam E (stableN0 q + k) j (stableS0 q + k + 1) z)

/-- **`η_*` sends the stable class of a stage representative to its class in `π_q^{seq} Q E`.** -/
theorem stage_class (j : ℕ) : ∀ (k : ℕ)
    (z : hπ (stableS0 q + k + 2) (rp (E.qTerm (stableN0 q + k) j))),
    ιS q E.qSpectrum k (hπMap _ (rmap (colimit.ι (E.qDiagram (stableN0 q + k)) j)) z) =
      stableHomotopyGroupMap E.qUnitHom q (Dst E q j k z) := by
  induction j with
  | zero =>
    intro k z
    change _ = stableHomotopyGroupMap E.qUnitHom q (ιS q E k _)
    refine Eq.trans ?_ (stableHomotopyGroupMap_ιS q E.qUnitHom k _).symm
    refine congrArg (ιS q E.qSpectrum k) ?_
    refine Eq.trans ?_ (hπMap_congr _ (realMap_qUnitHom E (stableN0 q + k)) _).symm
    refine Eq.trans ?_ (hπMap_comp _ _ _ _).symm
    exact congrArg (hπMap _ (rmap (colimit.ι (E.qDiagram (stableN0 q + k)) 0)))
      (hπMap_unitPt_epsP E (stableN0 q + k) (stableS0 q + k + 1) z).symm
  | succ j ih =>
    intro k z
    rw [← ιS_succ]
    erw [suspMap_qSpectrum_ι_succ E (stableN0 q + k) j (stableS0 q + k + 1) z]
    exact ih (k + 1) _

/-- **Compatibility of `Dst` with the stage transitions.** -/
theorem Dst_qTrans (j : ℕ) : ∀ (k : ℕ)
    (z : hπ (stableS0 q + k + 2) (rp (E.qTerm (stableN0 q + k) j))),
    Dst E q (j + 1) k (hπMap _ (rmap (E.qTrans (stableN0 q + k) j)) z) = Dst E q j k z := by
  induction j with
  | zero =>
    intro k z
    change ιS q E (k + 1) (hπMap _ (epsP _) (lam E (stableN0 q + k) 0 (stableS0 q + k + 1)
      (hπMap _ (rmap (E.qTrans (stableN0 q + k) 0)) z))) = ιS q E k _
    exact (congrArg (ιS q E (k + 1)) (epsP_lam_qTrans_zero E (stableN0 q + k)
      (stableS0 q + k + 1) z)).trans (ιS_succ q E k _)
  | succ j ih =>
    intro k z
    change Dst E q (j + 1) (k + 1) (lam E (stableN0 q + k) (j + 1) (stableS0 q + k + 1)
      (hπMap _ (rmap (E.qTrans (stableN0 q + k) (j + 1))) z)) = Dst E q j (k + 1) _
    exact (congrArg (Dst E q (j + 1) (k + 1)) (lam_qTrans E _ _ _ z)).trans (ih (k + 1) _)

/-- Iterated compatibility: `Dst` at stage `j` of the pushed stage-`0` class. -/
theorem Dst_map_zero (k j : ℕ)
    (z : hπ (stableS0 q + k + 2) (rp (E.qTerm (stableN0 q + k) 0))) :
    Dst E q j k (hπMap _ (rmap ((E.qDiagram (stableN0 q + k)).map
      (homOfLE (Nat.zero_le j)))) z) = Dst E q 0 k z := by
  induction j with
  | zero =>
    have e0 : rmap ((E.qDiagram (stableN0 q + k)).map (homOfLE (Nat.zero_le 0))) =
        𝟙 (rp (E.qTerm (stableN0 q + k) 0)) := by
      rw [show (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0) = 𝟙 0 from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id]
      exact rmap_id' _
    exact congrArg (Dst E q 0 k) ((hπMap_congr _ e0 z).trans (hπMap_id _ _ z))
  | succ j ih =>
    have e1 : (E.qDiagram (stableN0 q + k)).map (homOfLE (Nat.zero_le (j + 1))) =
        (E.qDiagram (stableN0 q + k)).map (homOfLE (Nat.zero_le j)) ≫
          E.qTrans (stableN0 q + k) j := by
      rw [show (homOfLE (Nat.zero_le (j + 1)) : (0 : ℕ) ⟶ j + 1) =
        homOfLE (Nat.zero_le j) ≫ homOfLE (Nat.le_add_right j 1) from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_comp, qDiagram_map_succ]
      rfl
    exact (congrArg (Dst E q (j + 1) k) ((hπMap_congr _ ((congrArg rmap e1).trans
      (rmap_comp _ _)) z).trans (hπMap_comp _ _ _ z))).trans ((Dst_qTrans E q j k _).trans ih)

end Stable

/-! ### The main theorem -/

lemma bijective_colimit_ι_of_isOmegaSpectrum {F : Spectrum.{u}} (hF : F.IsOmegaSpectrum)
    (q : ℤ) (k : ℕ) : Function.Bijective (colimit.ι (F.stableDiagram q) k) := by
  refine RelativeCategoryHammocks.bijective_colimit_ι _ (RelativeCategoryHammocks.bijective_map_of_succ _ fun k => ?_) k
  rw [stableDiagram_map_succ]
  exact (Additive.ofMul.bijective.comp
    (RelativeCategoryHammocks.bijective_suspMap hF (stableN0 q + k) (stableS0 q + k + 1))).comp
    Additive.toMul.bijective

instance (E : Spectrum.{u}) (n j : ℕ) :
    SSet.KanComplex (toSSet.obj ((E.qDiagram n).obj j)) :=
  inferInstanceAs (SSet.KanComplex (toSSet.obj (E.qTerm n j)))

/-- For every integer `q`, the unit
`η : E → Q E` induces an isomorphism `π_q^{seq} E ≅ π_q^{seq} Q E` of sequential colimit groups. -/
theorem explicit_omega_stable_homotopy_isomorphism (E : Spectrum.{u}) (q : ℤ) :
    IsIso (stableHomotopyGroupMap E.qUnitHom q) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hQ := (explicit_omega_colimit_fibrancy E).2
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  constructor
  · intro a a' h
    obtain ⟨k₁, y₁, rfl⟩ := Concrete.colimit_exists_rep (E.stableDiagram q) a
    obtain ⟨k₂, y₂, rfl⟩ := Concrete.colimit_exists_rep (E.stableDiagram q) a'
    -- move both representatives to the stage `k = max k₁ k₂`
    let k := max k₁ k₂
    have e₁ := colimit.w (E.stableDiagram q) (homOfLE (le_max_left k₁ k₂))
    have e₂ := colimit.w (E.stableDiagram q) (homOfLE (le_max_right k₁ k₂))
    rw [← e₁, ← e₂] at h ⊢
    rw [ConcreteCategory.comp_apply] at h ⊢
    rw [ConcreteCategory.comp_apply] at h ⊢
    set x : hπ (stableS0 q + k + 2) (E.realPt (stableN0 q + k)) :=
      Additive.toMul (((E.stableDiagram q).map (homOfLE (le_max_left k₁ k₂))) y₁)
    set x' : hπ (stableS0 q + k + 2) (E.realPt (stableN0 q + k)) :=
      Additive.toMul (((E.stableDiagram q).map (homOfLE (le_max_right k₁ k₂))) y₂)
    change ιS q E k x = ιS q E k x'
    change stableHomotopyGroupMap E.qUnitHom q (ιS q E k x) = stableHomotopyGroupMap E.qUnitHom q (ιS q E k x') at h
    rw [stableHomotopyGroupMap_ιS, stableHomotopyGroupMap_ιS] at h
    have h1 := Additive.ofMul.injective ((bijective_colimit_ι_of_isOmegaSpectrum hQ q k).1 h)
    -- the level map factors through the stage-`0` unit
    have hlev : ∀ w : hπ (stableS0 q + k + 2) (E.realPt (stableN0 q + k)),
        hπMap _ (realMap E.qUnitHom (stableN0 q + k)) w =
          hπMap _ (rmap (colimit.ι (E.qDiagram (stableN0 q + k)) 0))
            (hπMap _ (rmap (E.unitPt (stableN0 q + k))) w) := by
      intro w
      exact (hπMap_congr _ (realMap_qUnitHom E (stableN0 q + k)) w).trans (hπMap_comp _ _ _ w)
    rw [hlev, hlev] at h1
    obtain ⟨j, hj, hjeq⟩ := exists_stage_eq _ (E.qDiagram (stableN0 q + k)) _ _ h1
    have hD : Dst E q 0 k (hπMap _ (rmap (E.unitPt (stableN0 q + k))) x) =
        Dst E q 0 k (hπMap _ (rmap (E.unitPt (stableN0 q + k))) x') :=
      (Dst_map_zero E q k j _).symm.trans ((congrArg (Dst E q j k) hjeq).trans
        (Dst_map_zero E q k j _))
    change ιS q E k (hπMap _ (epsP _) (hπMap _ (rmap (E.unitPt _)) x)) =
      ιS q E k (hπMap _ (epsP _) (hπMap _ (rmap (E.unitPt _)) x')) at hD
    exact (congrArg (ιS q E k) (hπMap_epsP_unitPt E _ _ x)).symm.trans
      (hD.trans (congrArg (ιS q E k) (hπMap_epsP_unitPt E _ _ x')))
  · intro b
    obtain ⟨k, y, rfl⟩ := Concrete.colimit_exists_rep (E.qSpectrum.stableDiagram q) b
    obtain ⟨j, z, hz⟩ := exists_stage_rep _ (E.qDiagram (stableN0 q + k)) (Additive.toMul y)
    refine ⟨Dst E q j k z, ?_⟩
    refine (stage_class E q j k z).symm.trans ?_
    exact congrArg (fun w => colimit.ι (E.qSpectrum.stableDiagram q) k (Additive.ofMul w)) hz

end

end StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
