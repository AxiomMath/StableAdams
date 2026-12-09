module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.TriangularStageClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.ConeClassBoundary
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.SuspensionIso
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

theorem typedTriClass_higherIter (E : Spectrum.{u}) (q : ℤ) (n t : ℕ)
    (hn : triN q ≤ n) (ht : triDeg q n = t + 1)
    (z : triObj E n (t + 1) 0) (k : ℕ) (hd : triDeg q (n + k) = t + k + 1) :
    typedTriClass E q n (n + k) (t + k + 1) k hn (by omega) hd (by omega)
      (higherStageIter E n t z k) =
      typedTriClass E q n n (t + 1) 0 hn le_rfl ht (Nat.sub_self _) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd' : triDeg q (n + k) = t + k + 1 := by
      have hs := triDeg_succ (hn.trans (Nat.le_add_right n k))
      have : n + (k + 1) = (n + k) + 1 := by omega
      rw [this, hs] at hd
      omega
    have hs := typedTriClass_step E q n (n + k) (t + k + 1) k hn (by omega) hd'
      (by omega) (by simpa [Nat.add_assoc] using hd) (by omega)
    exact (ConcreteCategory.congr_hom hs (higherStageIter E n t z k)).trans (ih hd')

theorem typedTriClass_diagonal (E : Spectrum.{u}) (q : ℤ) (j d : ℕ)
    (hd : triDeg q (triN q + j) = d)
    (he : triObj E (triN q + j) d 0 = (E.stableDiagram q).obj (k0 q + j)) :
    typedTriClass E q (triN q + j) (triN q + j) d 0 (Nat.le_add_right _ _)
      le_rfl hd (Nat.sub_self _) = eqToHom he ≫ colimit.ι (E.stableDiagram q) (k0 q + j) := by
  have e₀ : triObj E (triN q + j) d 0 = (triFunctor E q).obj ((TriangularSuspensionColimit.diag q).obj j) := by
    change triObj E (triN q + j) d 0 = triG E q (triN q + j) (triN q + j)
    unfold triG
    rw [hd, Nat.sub_self]
  change eqToHom e₀ ≫ colimit.ι (triFunctor E q) ((TriangularSuspensionColimit.diag q).obj j) ≫
    (triColimIso E q).hom = _
  rw [ι_diag_triColimIso_hom, ← Category.assoc, eqToHom_trans]

theorem typedTriClass_delta {A B C D : Spectrum.{u}}
    (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D) (fg' : B ⟶ D)
    [∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
    (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n))
    (hw : fi ≫ fg' = fg ≫ fi') (q : ℤ) (n m t k : ℕ)
    (hp : (n, m) ∈ Vq q) (et : (q + m).toNat - 3 = t) (ek : m - n = k)
    (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2)
    (ed : triDeg q m = t + 1) (ea : triDeg (q - 1) m = t) :
    typedTriClass D q n m (t + 1) k (Vq_sub_T hp).1.1 (Vq_sub_T hp).1.2 ed ek ≫
        deltaSeq fi fg fi' fg' h hw q =
      deltaHom fi fg fi' fg' h hw n t k hk ht ≫
        typedTriClass A (q - 1) n m t k (Vq_sub_T hp).2.1 (Vq_sub_T hp).2.2 ea ek := by
  ext z
  have e₀ : triObj D n (t + 1) k = triG D q n m := by unfold triG; rw [ed, ek]
  have e₁ : triObj A n t k = triG A (q - 1) n m := by unfold triG; rw [ea, ek]
  have hv := deltaSeq_ι fi fg fi' fg' h hw q hp (eqToHom e₀ z)
  rw [deltaG_apply fi fg fi' fg' h hw q n m hp t k et ek hk ht e₀.symm e₁] at hv
  simp only [← ConcreteCategory.comp_apply
    (eqToHom e₀) (eqToHom e₀.symm), eqToHom_trans, eqToHom_refl,
    ConcreteCategory.id_apply] at hv
  change deltaSeq fi fg fi' fg' h hw q
    ((triColimIso D q).hom (colimit.ι (triFunctor D q) (vT hp) (eqToHom e₀ z))) =
    (triColimIso A (q - 1)).hom (colimit.ι (triFunctor A (q - 1)) (vT' hp)
      (eqToHom e₁ (deltaC fi fg fi' fg' h hw n t k hk ht z)))
  exact hv

theorem cone_stable_boundary (E : Spectrum.{u}) (q : ℤ) (n t : ℕ)
    (hn : triN (q - 1) ≤ n) (hd : triDeg q n = t + 1)
    (ha : triDeg (q - 1) n = t)
    (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    Positive.delta E q (typedTriClass (doubleCone E) q n n (t + 1) 0
      (by unfold triN at *; omega) le_rfl hd (Nat.sub_self _) (coneAbsoluteClass E n t a)) =
      (-1 : ℤ) ^ n • typedTriClass E (q - 1) n n t 0 hn le_rfl ha (Nat.sub_self _)
        (Additive.ofMul ⟦a⟧) := by
  have hqn : q + n = t + 3 := by
    have h := triDeg_add_two (q := q) (m := n) (by unfold triN at *; omega)
    rw [hd] at h
    push_cast at h
    omega
  let k := t + 10
  have hp : (n, n + k) ∈ Vq q := by
    unfold Vq triN at *
    dsimp [k]
    omega
  have hk : 3 ≤ k := by omega
  have ht : t + k + 4 < 2 * k - 2 := by omega
  have ed : triDeg q (n + k) = t + k + 1 := by unfold triDeg; omega
  have ea : triDeg (q - 1) (n + k) = t + k := by unfold triDeg; omega
  have hj := typedTriClass_higherIter (doubleCone E) q n t (Vq_sub_T hp).1.1 hd
    (coneAbsoluteClass E n t a) k ed
  rw [← hj]
  have hv := ConcreteCategory.congr_hom
    (typedTriClass_delta (inclusion E) (inclusion E) (right E) (left E)
      (isPushout_level (doubleCone_isPushout E).flip) (doubleCone_isPushout E).w
      q n (n + k) (t + k) k hp (by omega) (by omega) hk ht ed ea)
    (higherStageIter (doubleCone E) n t (coneAbsoluteClass E n t a) k)
  simp only [ConcreteCategory.comp_apply] at hv
  change Positive.delta E q _ = _
  rw [show Positive.delta E q = deltaSeq (inclusion E) (inclusion E) (right E) (left E)
    (isPushout_level (doubleCone_isPushout E).flip) (doubleCone_isPushout E).w q from rfl]
  rw [hv]
  change typedTriClass E (q - 1) n (n + k) (t + k) k _ _ ea _
    (deltaC (inclusion E) (inclusion E) (right E) (left E)
      (isPushout_level (doubleCone_isPushout E).flip) (doubleCone_isPushout E).w
      n (t + k) k hk ht _) = _
  rw [cone_corrected_boundary, map_zsmul, typedTriClass_iter]

end StableAdams.SequentialMappingCone.OrderedStableSuspension
