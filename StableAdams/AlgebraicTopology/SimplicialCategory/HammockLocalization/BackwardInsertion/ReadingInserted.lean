module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.Reading
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.SuffixExtension
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Readings of inserted hammocks

The second
composite: start with a smaller word and insert the central identity of its common middle
object `A`. For `G : 𝒞 ⥤ 𝒲_q(- +^(i+j) -; X, Y)` and the reading `ρ` of the inserted
hammocks `G ⋙ insF (insIns i j)`, the central backward arrow of every input is an identity
(`ins_e`, `ins_w`), and the smaller original word of the reading is `G` itself (`occ_eq`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.ReadIns

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Read StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun (QA dg)
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC (exM exM_P exM_eq Wq' oo oo_cf)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {q i j : ℕ} {X Y : McfS M}

/-- The small hammocks `𝒲_q(- +^(i+j) -; X, Y)`. -/
abbrev SS (q i j : ℕ) (X Y : McfS M) := DegreewiseStandardLocalization.BwdIns.Z q (mpm (i + j)) X Y

/-- The insertion functor (identity-column form). -/
abbrev insQ (q i j : ℕ) (X Y : McfS M) : SS q i j X Y ⥤ BB q i j X Y :=
  insF (insIns i j) (toDeg q X) (toDeg q Y)

lemma d_val (k : Fin ((mpm2 i j).n + 1)) :
    ((insIns i j).d k).val = if k.val ≤ i + 1 then k.val else k.val - 1 := rfl

lemma d_vx (n : ℕ) : ((insIns i j).d (vx i j n)).val =
    if min n (i + j + 3) ≤ i + 1 then min n (i + j + 3) else min n (i + j + 3) - 1 := rfl

lemma insQ_obj_vx (B : SS q i j X Y) (n : ℕ) (k : Vtx (mpm (i + j)))
    (h : (if min n (i + j + 3) ≤ i + 1 then min n (i + j + 3) else min n (i + j + 3) - 1) =
      (k : Fin _).val) :
    ((insQ q i j X Y).obj B).G.obj (vx i j n) = B.G.obj k :=
  congrArg B.G.obj (Fin.ext ((d_vx n).trans h))

variable {𝒞 : Type u'} [Category.{v'} 𝒞] (G : 𝒞 ⥤ SS q i j X Y) {r₁ r₂ : ℕ}
  (ρ : RD (G ⋙ insQ q i j X Y) r₁ r₂)

lemma ins_e (c : 𝒞) : ((readG ρ).obj c).B 0 = ((readG ρ).obj c).A i := by
  change oo (((insQ q i j X Y).obj (G.obj c)).G.obj (vx i j (i + 2 + 0))) =
    oo (((insQ q i j X Y).obj (G.obj c)).G.obj (vx i j (i + 1)))
  rw [insQ_obj_vx _ _ (⟨i + 1, by change _ < i + j + 2 + 1; omega⟩ : Fin _)
      (by (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega),
    insQ_obj_vx _ _ (⟨i + 1, by change _ < i + j + 2 + 1; omega⟩ : Fin _)
      (by (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega)]

lemma hom_eq_eqToHom {Z Z' W' : Deg (McfS M) q} (f : unDeg Z ⟶ unDeg Z') (h : Z = W')
    (h' : Z' = W') (hf : HEq ((degF (C := McfS M) q).map f) (𝟙 W')) :
    f.hom = eqToHom (congrArg (fun T : Deg (McfS M) q => oo T) (h.trans h'.symm)) := by
  subst h h'
  have : f = 𝟙 _ := RestrictedEndRoofComparison.DT.degF_injective (C := McfS M) q
    ((eq_of_heq hf).trans ((degF (C := McfS M) q).map_id _).symm)
  subst this; rfl

lemma ins_w (c : 𝒞) : ((readG ρ).obj c).w = eqToHom (ins_e G ρ c) := by
  have hb := insF_bwd_eq (insIns i j) (G.obj c)
    (⟨i + 1, by change _ < i + j + 3; omega⟩ : Fin (mpm2 i j).n) mpm2_s_m rfl
  refine (hom_eq_eqToHom _ (insQ_obj_vx (G.obj c) _
      (⟨i + 1, by change _ < i + j + 2 + 1; omega⟩ : Fin _) (by (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega))
    (insQ_obj_vx (G.obj c) _ (⟨i + 1, by change _ < i + j + 2 + 1; omega⟩ : Fin _)
      (by (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega)) ?_).trans rfl
  refine (bo_heq _ _ _ _ _).trans (hb.trans ?_)
  exact FreeFactorHammockSplitting.Ins.hid' (congrArg (G.obj c).G.obj (Fin.ext (by
    show (if _ ≤ i + 1 then _ else _) = _
    simp)))

lemma mpm_lt (p : Fin (mpm (i + j)).n) : p.val < i + j + 2 := p.isLt

lemma occ_ob (c : 𝒞) (k : Fin ((mpm (i + j)).n + 1)) :
    (Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).toDat.ob c k = (G.obj c).G.obj k := by
  show ob1 i j (toDeg q X) (toDeg q Y) _ _ k.val = _
  have hk : k.val < i + j + 3 := k.isLt
  by_cases h0 : k.val = 0
  · rw [h0, ob1_x]
    exact (G.obj c).src.symm.trans (congrArg (G.obj c).G.obj (Fin.ext (by simp [toV, h0])))
  by_cases h1 : k.val ≤ i + 1
  · rw [ob1_P _ _ _ _ h0 h1]
    exact insQ_obj_vx _ _ _ (by (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega)
  by_cases h2 : k.val ≤ i + j + 1
  · rw [ob1_S _ _ _ _ ((Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).e c) (by omega) h2]
    exact insQ_obj_vx _ _ _ (by (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega)
  · rw [ob1_y _ _ _ _ (by omega)]
    exact (G.obj c).tgt.symm.trans (congrArg (G.obj c).G.obj (Fin.ext (by simp [toV]; omega)))

lemma pos_val (p : Fin (mpm2 i j).n) (hp : p.val ≠ (insIns i j).m) :
    ((insIns i j).pos p hp).val = if p.val < i + 1 then p.val else p.val - 1 := rfl

/-- **The smaller original word of the reading of inserted hammocks is the hammock functor.** -/
theorem occ_eq : mkF (Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).toDat = G := by
  refine mkF_eq_of_heq _ G (occ_ob G ρ) (fun c p h => ?_) (fun c p h => ?_)
    (fun {c c'} φ k => ?_)
  · obtain ⟨h0, h1⟩ := mpm_fwd i j h
    have hp := mpm_lt p
    change HEq ((Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).fw c p.val
      (mpm_fwd i j h) p.isLt) _
    by_cases hP : p.val ≤ i
    · refine ((Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).fw_P c p.val _ _ hP).trans ?_
      refine lq_heq (ρ.hP c (p.val - 1) (by omega)) ?_
      refine (fc_heq _ _ _ _).trans ?_
      have hm : (⟨p.val - 1 + 1, by change _ < i + j + 3; omega⟩ : Fin (mpm2 i j).n).val ≠
          (insIns i j).m := by change _ ≠ i + 1; simp; omega
      refine (insF_fwd_ne (insIns i j) (G.obj c) _ _ hm).trans ?_
      exact FreeFactorHammockSplitting.Ins.hfwd _ (Fin.ext (by rw [pos_val]; (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega)) _ _
    · refine ((Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).fw_S c p.val _ _ hP).trans ?_
      refine lq_heq (ρ.hS c (p.val - (i + 1)) (by omega)) ?_
      refine (fc_heq _ _ _ _).trans ?_
      have hm : (⟨i + 2 + (p.val - (i + 1)), by change _ < i + j + 3; omega⟩ :
          Fin (mpm2 i j).n).val ≠ (insIns i j).m := by change _ ≠ i + 1; simp; omega
      refine (insF_fwd_ne (insIns i j) (G.obj c) _ _ hm).trans ?_
      exact FreeFactorHammockSplitting.Ins.hfwd _ (Fin.ext (by rw [pos_val]; (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega)) _ _
  · have hp := mpm_lt p
    change HEq ((Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).bw c p.val
      (mpm_bwd i j h)) _
    rcases mpm_bwd i j h with h0 | h2
    · refine ((Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).bw_a c p.val _ h0).trans ?_
      refine (bo_heq _ _ _ _ _).trans ?_
      have hm : (⟨0, by change _ < i + j + 3; omega⟩ : Fin (mpm2 i j).n).val ≠
          (insIns i j).m := by change _ ≠ i + 1; simp
      refine (insF_bwd_ne (insIns i j) (G.obj c) _ _ hm).trans ?_
      exact FreeFactorHammockSplitting.Ins.hbwd _ (Fin.ext (by rw [pos_val]; (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega)) _ _
    · refine ((Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).bw_b c p.val _ h2).trans ?_
      refine (bo_heq _ _ _ _ _).trans ?_
      have hm : (⟨i + j + 2, by change _ < i + j + 3; omega⟩ : Fin (mpm2 i j).n).val ≠
          (insIns i j).m := by change _ ≠ i + 1; simp; omega
      refine (insF_bwd_ne (insIns i j) (G.obj c) _ _ hm).trans ?_
      exact FreeFactorHammockSplitting.Ins.hbwd _ (Fin.ext (by rw [pos_val]; (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega)) _ _
  · change HEq (((Occd (readG ρ) ρ.π₁ ρ.π₂ (ins_e G ρ) (ins_w G ρ)).vfOf φ).vv k.val) _
    have hk : k.val < i + j + 3 := k.isLt
    by_cases h0 : k.val = 0
    · refine (CD1.VF.vv_x _ _ h0).trans ?_
      have hk0 : k = toV 0 := Fin.ext (by simp [toV, h0])
      subst hk0
      rw [(G.map φ : HamHom _ _).src]
      exact (heq_eqToHom_id _ (G.obj c).src).symm
    by_cases h1 : k.val ≤ i + 1
    · refine (CD1.VF.vv_P _ _ h0 h1).trans ?_
      refine (heq_of_eq (vo_map_eq _ _)).trans ?_
      exact heq_v (G.map φ : HamHom _ _) (Fin.ext (by
        show (if min _ (i + j + 3) ≤ i + 1 then min _ (i + j + 3) else min _ (i + j + 3) - 1) = _
        (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega))
    by_cases h2 : k.val ≤ i + j + 1
    · refine (CD1.VF.vv_S _ _ (by omega) h2).trans ?_
      refine (heq_of_eq (vo_map_eq _ _)).trans ?_
      exact heq_v (G.map φ : HamHom _ _) (Fin.ext (by
        show (if min _ (i + j + 3) ≤ i + 1 then min _ (i + j + 3) else min _ (i + j + 3) - 1) = _
        (try simp only [Fin.val_mk]) <;> (try split_ifs) <;> omega))
    · refine (CD1.VF.vv_y _ _ (by omega)).trans ?_
      have hk0 : k = toV (Fin.last _) := Fin.ext (by simp [toV]; omega)
      subst hk0
      rw [(G.map φ : HamHom _ _).tgt]
      exact (heq_eqToHom_id _ (G.obj c).tgt).symm

/-! ### Any functor equal to the insertion -/

section General

variable {J : SS q i j X Y ⥤ BB q i j X Y} (hJ : J = insQ q i j X Y)
  (ρ' : RD (G ⋙ J) r₁ r₂)

include hJ in
lemma ins_e' (c : 𝒞) : ((readG ρ').obj c).B 0 = ((readG ρ').obj c).A i := by
  subst hJ; exact ins_e G ρ' c

include hJ in
lemma ins_w' (c : 𝒞) : ((readG ρ').obj c).w = eqToHom (ins_e' G hJ ρ' c) := by
  subst hJ; exact ins_w G ρ' c

include hJ in
theorem occ_eq' :
    mkF (Occd (readG ρ') ρ'.π₁ ρ'.π₂ (ins_e' G hJ ρ') (ins_w' G hJ ρ')).toDat = G := by
  subst hJ; exact occ_eq G ρ'

end General

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.ReadIns
