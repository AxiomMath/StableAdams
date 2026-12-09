module

public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.PowerDiagramPathSquare
public import StableAdams.AlgebraicTopology.GammaSpace.Special
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.Associative

@[expose] public section

/-!
# Grouplike special Γ-spaces have grouplike rectifications

For a special Γ-space `B` (`GammaSpace.{u}`, the universe of the rectification)
which is grouplike
(`SegalSpectrification.CoherentGamma.IsGrouplike`: the commutative monoid `π₀|B(𝟏)|` with multiplication
induced by the fold is a group), every vertex of the strict rectification `A_B = Ψ (XB B)` has a
right inverse in `π₀` (**`rInv_AB`**). The proof transports inverses along the zigzag
`B(𝟏) ← WB(𝟏) → A_B`, using that both maps are `π₀`-bijective, that the coherent fold of `WB`
is carried to `B(fold)` and to the strict multiplication, and the Segal bijection of `B`.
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

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.PtSSet
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

variable (B : GammaSpace.{u}) (hB : B.IsSpecial)

/-- The special Γ-space `B` as an object of the coherent model. -/
def spB : SpecialGamma.{u} := ⟨B, hB⟩

/-- **Inverses in the commutative monoid `π₀ B(𝟏)`** from grouplikeness. -/
lemma exists_inv_pi0 (hg : IsGrouplike (spB B hB)) (c : (lev (spB B hB) 1).π₀) :
    ∃ d, c * d = 1 := by
  obtain ⟨b, hb⟩ := (isGrouplike_iff (spB B hB)).1 hg ((piZeroEquiv (spB B hB)).symm c)
  refine ⟨piZeroEquiv (spB B hB) b, ?_⟩
  have h := congrArg (piZeroEquiv (spB B hB)) hb
  rw [piZeroEquiv_mul, Equiv.apply_symm_apply] at h
  exact h.trans ((piZeroEquiv (spB B hB)).apply_symm_apply 1)

/-- The basepoint vertex of `WB(𝟏)`. -/
abbrev ptW : (toSSet.obj ((WB B).A.obj.obj (P 1))) _⦋0⦌ :=
  (((WB B).A.obj.obj (P 1)).obj (op ⦋0⦌)).point

lemma zL_pt : (zL B).app _ (ptW B) = basepoint (spB B hB) :=
  (((epsB B).f.hom.app (P 1)).app (op ⦋0⦌)).map_point

lemma zR_pt : (zR B).app _ (ptW B) = ((AB B).A.obj (op ⦋0⦌)).point := by
  change ((((chiB B).f.hom.app (P 1)).app (op ⦋0⦌)).toFun (ptW B)) 0 = _
  rw [(((chiB B).f.hom.app (P 1)).app (op ⦋0⦌)).map_point]
  rfl

lemma zR_fold_app (z : (toSSet.obj ((WB B).A.obj.obj ⟨FinPt.of 2⟩)) _⦋0⦌) :
    (zR B).app _ ((labAct (WB B) (FinPt.fold 2)).app _ z) =
      mul (k := op ⦋0⦌) ((zR B).app _ ((labAct (WB B) (FinPt.proj 2 0)).app _ z))
        ((zR B).app _ ((labAct (WB B) (FinPt.proj 2 1)).app _ z)) :=
  congrArg (fun φ => φ.app (op ⦋0⦌) z) (zR_fold B)

lemma zL_labAct_app {n : ℕ} (α : FinPt.of n ⟶ FinPt.of 1)
    (z : (toSSet.obj ((WB B).A.obj.obj ⟨FinPt.of n⟩)) _⦋0⦌) :
    (zL B).app _ ((labAct (WB B) α).app _ z) = B.act α _ ((zLm B (FinPt.of n)).app _ z) :=
  congrArg (fun φ => φ.app (op ⦋0⦌) z) (zLm_labAct B α)

/-- **The rectification of a grouplike special Γ-space is grouplike**: every vertex of `A_B`
has a right inverse in `π₀`. -/
theorem rInv_AB (hg : IsGrouplike (spB B hB)) : RInv (AB B) := by
  intro a
  have hzR := (zR_weak B hB).bijective_mapπ₀
  have hzL := (zL_weak B).bijective_mapπ₀
  have hz2 : Function.Bijective (SSet.mapπ₀ (zLm B (FinPt.of 2))) :=
    (epsD_weak (XB B) (P 2)).bijective_mapπ₀
  -- `a` comes from `WB(𝟏)`
  obtain ⟨c1, hc1⟩ := hzR.2 (SSet.π₀.mk a)
  obtain ⟨w1, rfl⟩ := SSet.π₀.mk_surjective c1
  -- its inverse in `π₀ B(𝟏)`
  obtain ⟨y, hy⟩ := exists_inv_pi0 B hB hg (SSet.π₀.mk ((zL B).app _ w1))
  -- a vertex of `B(𝟐)` with Segal coordinates `([zL w1], y)`, lifted to `WB(𝟐)`
  set c2 := (segπ₀ (spB B hB)).symm (SSet.π₀.mk ((zL B).app _ w1), y)
  obtain ⟨d2, hd2⟩ := hz2.2 c2
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective d2
  rw [SSet.mapπ₀_mk] at hd2
  have hd2' : SSet.π₀.mk (X := lev (spB B hB) 2) ((zLm B (FinPt.of 2)).app _ z) = c2 := hd2
  have hseg : segπ₀ (spB B hB) (SSet.π₀.mk (X := lev (spB B hB) 2)
      ((zLm B (FinPt.of 2)).app _ z)) = (SSet.π₀.mk ((zL B).app _ w1), y) :=
    (congrArg (segπ₀ (spB B hB)) hd2').trans (Equiv.apply_symm_apply _ _)
  have hs := (segπ₀_mk (spB B hB) ((zLm B (FinPt.of 2)).app _ z)).symm.trans hseg
  obtain ⟨h0, h1⟩ := Prod.mk.inj hs
  set u0 := (labAct (WB B) (FinPt.proj 2 0)).app _ z
  set u1 := (labAct (WB B) (FinPt.proj 2 1)).app _ z
  set f := (labAct (WB B) (FinPt.fold 2)).app _ z
  -- `u0` is in the component of `w1`
  have hu0 : SSet.π₀.mk u0 = SSet.π₀.mk w1 := by
    refine hzL.1 ?_
    change SSet.π₀.mk ((zL B).app _ u0) = SSet.π₀.mk ((zL B).app _ w1)
    rw [zL_labAct_app]
    exact h0
  -- the fold of `z` is in the component of the basepoint
  have hf : SSet.π₀.mk f = SSet.π₀.mk (ptW B) := by
    refine hzL.1 ?_
    change SSet.π₀.mk ((zL B).app _ f) = SSet.π₀.mk ((zL B).app _ (ptW B))
    rw [zL_labAct_app, zL_pt]
    have hm := π₀_mul_spec (spB B hB) (c := SSet.π₀.mk ((zLm B (FinPt.of 2)).app _ z))
      (a := SSet.π₀.mk ((zL B).app _ w1)) (b := y) hseg
    rw [hy] at hm
    exact hm.symm
  refine ⟨(zR B).app _ u1, ?_⟩
  have ha : SSet.π₀.mk (X := U (AB B)) a = SSet.π₀.mk ((zR B).app _ u0) := by
    have e : SSet.mapπ₀ (zR B) (SSet.π₀.mk u0) = SSet.mapπ₀ (zR B) (SSet.π₀.mk w1) := by rw [hu0]
    exact hc1.symm.trans e.symm
  calc SSet.π₀.mk (X := U (AB B)) (mul (k := op ⦋0⦌) a ((zR B).app _ u1))
      = SSet.π₀.mk (X := U (AB B)) (mul (k := op ⦋0⦌) ((zR B).app _ u0) ((zR B).app _ u1)) :=
        mk_mul_left ha
    _ = SSet.π₀.mk (X := U (AB B)) ((zR B).app _ f) := by rw [zR_fold_app]
    _ = SSet.π₀.mk (X := U (AB B)) ((zR B).app _ (ptW B)) := by
        rw [← SSet.mapπ₀_mk, hf, SSet.mapπ₀_mk]
    _ = SSet.π₀.mk ((AB B).A.obj (op ⦋0⦌)).point := by rw [zR_pt]

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
