module

public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.PathSquare
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.TrivialBundle
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Translation
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.BarRealization
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.Rectification.AssociativeBarFaces
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The path squares of a power diagram are homotopy cartesian

For a reduced Barratt–Eccles algebra `C` (strict simplicial monoid) and its power diagram
`R C = powerDiagram.obj C`, `(R C)(𝐧) = Cⁿ`:

* `pP_rowCoord`: the projection `C^{q+1} = (R C)(P_q) → (R C)(S¹_q) = C^q` forgets the first
  coordinate;
* `sig K : C^{q+1} ≅ C × C^q` (first coordinate, projection), an isomorphism;
* `fibL_pathObj`: the fibre of `P(θ)` over the first nonbase point begins with the first nonbase
  point, so `P(θ)` acts on the first coordinate by right multiplication by a product `cK θ` of
  the remaining coordinates (`sig_comp_Phi`);
* **`psq_powerDiagram`**: if every vertex of `C` has a right inverse in `π₀` (`RInv C`), every path
  square of `R C` is homotopy cartesian (the fibre maps are right translations,
  `TrivialBundleFiberwiseEquivalence.rT_weak`, and `TrivialBundleFiberwiseEquivalence.hc_of_fibrewise` applies).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp
open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification (SuppMono pairwise_fibL pairwise_blk_one fibL_comp_of_suppMono idLab idLab_map idLab_comp idLab_id cnt_mono suppMono_circle circLab)
open StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence (weak_of_hc_id derivedFibre_cancel pt0 const_app_zero fibIncl weak_of_fibrewise
  isPullback_whiskerLeft_snd hc_of_fibrewise)

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalPath
  StableAdams.GammaSpaceHomotopyTheory.InvertibleVertexTranslation StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.PtSSet

attribute [local instance] KanQuillen.modelCategory

variable {C : Tmonad.{u}.Algebra}

/-! ### Fibres -/

lemma fibL_pathProj (K : SimplexCategoryᵒᵖ) (j : Fin (circle.obj K).n) :
    fibL (pathProj.app K) j = [j.succ.succ] := by
  refine fibL_eq_of _ _ _ (List.pairwise_singleton _ _) fun x => ⟨fun h => ?_, fun h => ?_⟩
  · have hx : x = j.succ.succ := List.mem_singleton.1 h
    rw [hx]
    exact pathProj_succ K j.succ
  · refine List.mem_singleton.2 ?_
    induction x using Fin.cases with
    | zero => exact absurd (h.symm.trans (pathProj_zero K)) (Fin.succ_ne_zero _)
    | succ z =>
      have e : (pathProj.app K).toFun z.succ = z := pathProj_succ K z
      rw [e] at h
      subst h
      rfl

lemma pathObj_map_one {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    (pathObj.map θ).toFun 1 = 1 := by
  show encM ((decM (1 : Fin (K.unop.len + 1 + 1))).comp θ.unop.toOrderHom) = 1
  rw [decM_one, uncut_zero_comp, encM_uncut_zero]

/-- The first nonbase point of `P_q`, as an index. -/
abbrev z0 (K : SimplexCategoryᵒᵖ) : Fin (pathObj.obj K).n := ⟨0, Nat.succ_pos _⟩

lemma z0_succ (K : SimplexCategoryᵒᵖ) : (z0 K).succ = (1 : (pathObj.obj K).Elt) :=
  Fin.ext (show 0 + 1 = (1 : Fin (K.unop.len + 1 + 1)).val by simp)

/-- The tail of the fibre of `P(θ)` over the first nonbase point. -/
def tailT {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : List (pathObj.obj K).Elt :=
  (fibL (pathObj.map θ) (z0 L)).tail

lemma fibL_pathObj {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    fibL (pathObj.map θ) (z0 L) = 1 :: tailT θ ∧ ∀ e ∈ tailT θ, 1 < e := by
  have h1 : (1 : (pathObj.obj K).Elt) ∈ fibL (pathObj.map θ) (z0 L) :=
    mem_fibL.2 ((pathObj_map_one θ).trans (z0_succ L).symm)
  have hp := pairwise_fibL (pathObj.map θ) (z0 L)
  have h0 : (0 : (pathObj.obj K).Elt) ∉ fibL (pathObj.map θ) (z0 L) := by
    exact fun h => absurd ((mem_fibL.1 h).symm.trans (pathObj.map θ).map_zero) (Fin.succ_ne_zero _)
  unfold tailT
  generalize fibL (pathObj.map θ) (z0 L) = l at h1 hp h0
  match l, h1, hp, h0 with
  | a :: t, h1, hp, h0 =>
    rw [List.pairwise_cons] at hp
    have ha : a = 1 := by
      rcases List.mem_cons.1 h1 with h | h
      · exact h.symm
      · exfalso
        have hlt := hp.1 1 h
        have : a = 0 := Fin.ext (by
          have h2 : a.val < (1 : Fin (K.unop.len + 1 + 1)).val := hlt
          simp only [Fin.val_one] at h2
          change a.val = 0
          omega)
        subst this
        exact h0 (List.mem_cons_self)
    subst ha
    exact ⟨rfl, hp.1⟩

/-! ### The power diagram -/

variable (C)

lemma pP_rowCoord (K : SimplexCategoryᵒᵖ) (j : Fin (circle.obj K).n) :
    pP (powerDiagram.obj C) K ≫ rowCoord (circle.obj K) j = rowCoord (pathObj.obj K) j.succ := by
  rw [labAct_rowCoord, fibL_pathProj]
  change lpHom [zEHom (C := C) (pathObj.obj K) j.succ.succ] = _
  rw [lpHom_singleton]
  exact zEHom_succ (C := C) (pathObj.obj K) j.succ

/-- `C^{q+1} → C × C^q`: the first coordinate and the projection. -/
def sig (K : SimplexCategoryᵒᵖ) : rowS C (pathObj.obj K) ⟶ U C ⊗ rowS C (circle.obj K) :=
  lift (rowCoord (pathObj.obj K) (z0 K)) (pP (powerDiagram.obj C) K)

lemma pP_app (K : SimplexCategoryᵒᵖ) (k : SimplexCategoryᵒᵖ) (z : (rowS C (pathObj.obj K)).obj k) :
    ((pP (powerDiagram.obj C) K).app k z : Fin (circle.obj K).n → C.A.obj k) =
      fun j => (z : Fin (K.unop.len + 1) → C.A.obj k) j.succ := by
  funext j
  exact congrArg (fun φ => φ.app k z) (pP_rowCoord C K j)

instance isIso_sig (K : SimplexCategoryᵒᵖ) : IsIso (sig C K) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun k => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun z z' hzz => ?_, fun p => ?_⟩
  · have h1 : (z : Fin (pathObj.obj K).n → C.A.obj k) (z0 K) =
        (z' : Fin (pathObj.obj K).n → C.A.obj k) (z0 K) := congrArg Prod.fst hzz
    have h2 := congrArg Prod.snd hzz
    change (pP (powerDiagram.obj C) K).app k z = (pP (powerDiagram.obj C) K).app k z' at h2
    have h2' := congrArg (fun w : Fin (circle.obj K).n → C.A.obj k => w)
      ((pP_app C K k z).symm.trans (h2.trans (pP_app C K k z')))
    funext i
    induction i using Fin.cases with
    | zero =>
      have e0 : (0 : Fin (K.unop.len + 1)) = z0 K := Fin.ext (by simp)
      rw [e0]; exact h1
    | succ j => exact congrFun h2' j
  · refine ⟨(Fin.cons p.1 p.2 : Fin (K.unop.len + 1) → C.A.obj k), ?_⟩
    refine Prod.ext rfl ?_
    change (pP (powerDiagram.obj C) K).app k _ = p.2
    rw [pP_app]
    rfl

variable {C}

/-- The product `cK θ` of the remaining coordinates of the first fibre of `P(θ)`. -/
def cK {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : rowS C (circle.obj K) ⟶ U C :=
  lpHom ((tailT θ).map fun e => zEHom (circle.obj K) ((pathProj.app K).toFun e))

lemma pP_zEHom (K : SimplexCategoryᵒᵖ) (e : (pathObj.obj K).Elt) (he : e ≠ 1) :
    pP (powerDiagram.obj C) K ≫ zEHom (circle.obj K) ((pathProj.app K).toFun e) =
      zEHom (pathObj.obj K) e := by
  induction e using Fin.cases with
  | zero =>
    have h0 : (pathProj.app K).toFun 0 = 0 := pathProj_zero K
    rw [h0, zEHom_zero, zEHom_zero, oneHom, oneHom, lpHom_comp]
    rfl
  | succ z =>
    induction z using Fin.cases with
    | zero => exact absurd Fin.succ_zero_eq_one he
    | succ w =>
      have h1 : (pathProj.app K).toFun w.succ.succ = w.succ := pathProj_succ K w.succ
      refine Eq.trans (congrArg (pP (powerDiagram.obj C) K ≫ ·)
        ((congrArg (zEHom (C := C) (circle.obj K)) h1).trans
          (zEHom_succ (C := C) (circle.obj K) w))) ?_
      exact (pP_rowCoord C K w).trans (zEHom_succ (C := C) (pathObj.obj K) w.succ).symm

lemma lpHom_cons' {W : SSet.{u}} (g : W ⟶ U C) (gs : List (W ⟶ U C)) :
    lpHom [g, lpHom gs] = lpHom (g :: gs) := by
  have := lpHom_flatten (C := C) [[g], gs]
  simp only [List.map_cons, List.map_nil, lpHom_singleton, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.cons_append, List.nil_append] at this
  exact this

/-- The sheared form of `P(θ)`: `(x₀, x) ↦ (x₀ · cK θ x, S¹(θ) x)`. -/
def Phi {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    U C ⊗ rowS C (circle.obj K) ⟶ U C ⊗ rowS C (circle.obj L) :=
  lift (lpHom [fst _ _, snd _ _ ≫ cK θ]) (snd _ _ ≫ cT (powerDiagram.obj C) θ)

lemma sig_comp_Phi {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    sig C K ≫ Phi θ = pT (powerDiagram.obj C) θ ≫ sig C L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have e1 : sig C K ≫ Phi θ ≫ fst _ _ =
        lpHom [rowCoord (pathObj.obj K) (z0 K), pP (powerDiagram.obj C) K ≫ cK θ] := by
      rw [Phi, lift_fst, lpHom_comp]
      simp only [List.map_cons, List.map_nil, sig, lift_fst, lift_snd_assoc]
    have e2 : pP (powerDiagram.obj C) K ≫ cK θ = lpHom ((tailT θ).map (zEHom (pathObj.obj K))) := by
      rw [cK, lpHom_comp, List.map_map]
      congr 1
      refine List.map_congr_left fun e he => ?_
      exact pP_zEHom K e (ne_of_gt ((fibL_pathObj θ).2 e he))
    have e3 : pT (powerDiagram.obj C) θ ≫ sig C L ≫ fst _ _ =
        lpHom ((fibL (pathObj.map θ) (z0 L)).map (zEHom (pathObj.obj K))) := by
      rw [sig, lift_fst]
      exact labAct_rowCoord _ _
    rw [Category.assoc, e1, e2, lpHom_cons', Category.assoc, e3, (fibL_pathObj θ).1, List.map_cons, ← z0_succ,
      zEHom_succ]
  · simp only [sig, Phi, Category.assoc, lift_snd, lift_snd_assoc]
    exact sqW _ θ

lemma fib_Phi {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (k : (rowS C (circle.obj K)) _⦋0⦌) :
    fibIncl (U C) k ≫ Phi θ ≫ fst _ _ = rT ((cK θ).app _ k) := by
  rw [Phi, lift_fst, lpHom_comp]
  simp only [List.map_cons, List.map_nil, lift_fst, lift_snd_assoc, SSet.comp_const,
    SSet.const_comp]
  rw [rT, evV, lift_muHom]

/-- **The path squares of a power diagram are homotopy cartesian** when every vertex has a right
inverse in `π₀`. -/
theorem psq_powerDiagram (hC : RInv C) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    PSq (powerDiagram.obj C) θ := by
  have hΦ : snd _ _ ≫ cT (powerDiagram.obj C) θ = Phi θ ≫ snd _ _ := (lift_snd _ _).symm
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ hΦ
    (𝟙 _) (sig C L) (𝟙 _) (sig C K) (by simp) (by rw [Category.comp_id, sig, lift_snd])
    (by rw [Category.comp_id, sig, lift_snd]) (sig_comp_Phi θ).symm
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_of_isIso _)
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_of_isIso _)).2 ?_
  refine hc_of_fibrewise _ (Phi θ) hΦ fun k => ?_
  rw [fib_Phi]
  exact rT_weak hC _

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
