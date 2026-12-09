module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Exactness
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.SuspendedExcisionNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the stable Mayer–Vietoris sequence in strict maps of pushout squares

Let
`(fi, fg, fi', fg')` on `A, B, C, D` and `(fi₂, fg₂, fi₂', fg₂')` on `A', B', C', D'` be actual
levelwise pushout squares of strict sequential spectra with levelwise monomorphic first legs, and
let `a : A ⟶ A'`, `b : B ⟶ B'`, `c : C ⟶ C'`, `d : D ⟶ D'` be a strict map of squares
(`fi ≫ b = a ≫ fi₂`, `fg ≫ c = a ≫ fg₂`, `fi' ≫ d = c ≫ fi₂'`, `fg' ≫ d = b ≫ fg₂'`). Then:

* the raw and corrected stage boundaries commute with the actual realized maps
  (`stDelta_natural`, `deltaC_natural`, `deltaG_natural`; `mvDelta_natural` for the map
  of pairs `Σᵏ|bₙ|`, `Σᵏ|dₙ|`);
* the colimit boundary and the stable boundary commute with the original induced maps
  (`cdelta_natural`, `deltaSeq_natural`), as do `(i_*, -f_*)` and `g_* + h_*`
  (`phiSeq_natural`, `psiSeq_natural`).
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision StableAdams.GammaSpaceHomotopyTheory.Spectrum

variable {A B C D A' B' C' D' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}}
  (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D) (fg' : B ⟶ D)
  (fi₂ : A' ⟶ B') (fg₂ : A' ⟶ C') (fi₂' : C' ⟶ D') (fg₂' : B' ⟶ D')
  (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D')

/-- The pair map `Σᵏ|bₙ| : (Σᵏ|Bₙ|, Σᵏ|iₙ|(Σᵏ|Aₙ|)) → (Σᵏ|B'ₙ|, Σᵏ|i₂ₙ|(Σᵏ|A'ₙ|))`. -/
def sqPair (hab : fi ≫ b = a ≫ fi₂) (n k : ℕ) :
    BasedPairMap (range (αS fi n k).1) (range (αS fi₂ n k).1) (ptAS fi n k) (ptAS fi₂ n k) where
  toContinuousMap := ((gHom b n).iter k).1
  mapsTo' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨((gHom a n).iter k).1 x, ?_⟩
    have h0 : ∀ y, (gHom b n).1 ((gHom fi n).1 y) = (gHom fi₂ n).1 ((gHom a n).1 y) :=
      realHom_comm (congrArg (fun φ : A ⟶ B' => φ.f n) hab)
    exact (iter_congr _ _ _ _ h0 k x).symm
  map_basepoint' := ((gHom b n).iter k).2

theorem iter_sq (hab : fi ≫ b = a ≫ fi₂) (n k : ℕ) (x : ((realPtSp A n).iter k).X) :
    ((gHom b n).iter k).1 ((αS fi n k).1 x) = (αS fi₂ n k).1 (((gHom a n).iter k).1 x) := by
  have h0 : ∀ y, (gHom b n).1 ((gHom fi n).1 y) = (gHom fi₂ n).1 ((gHom a n).1 y) :=
    realHom_comm (congrArg (fun φ : A ⟶ B' => φ.f n) hab)
  exact iter_congr _ _ _ _ h0 k x

/-- The `A`-corner transport commutes with the realized maps. -/
theorem φA_natural (hab : fi ≫ b = a ≫ fi₂) [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
    [hm₂ : ∀ n, Mono (PtSSet.toSSet.map (fi₂.f n))] (n k t : ℕ)
    (w : π_ (t + 1) ((realPtSp A n).iter k).X ((realPtSp A n).iter k).base) :
    fA t (sqPair fi fi₂ a b hab n k) (φIso (αS fi n k) (isEmbedding_αS fi n k) t w) =
      φIso (αS fi₂ n k) (isEmbedding_αS fi₂ n k) t
        (HomotopyGroup.mapHom (N := Fin (t + 1)) ((gHom a n).iter k).1 ((gHom a n).iter k).2 w) := by
  induction w using Quotient.inductionOn with | h p =>
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  ext y
  exact iter_sq fi fi₂ a b hab n k (p y)

theorem eS_sq_natural (hw : fi ≫ fg' = fg ≫ fi') (hw₂ : fi₂ ≫ fg₂' = fg₂ ≫ fi₂')
    (hab : fi ≫ b = a ≫ fi₂) (hcd : fi' ≫ d = c ≫ fi₂') (hbd : fg' ≫ d = b ≫ fg₂') (n k : ℕ) :
    (eS fi₂ fg₂ fi₂' fg₂' hw₂ n k).comp (sqPair fi fi₂ a b hab n k) =
      (sqPair fi' fi₂' c d hcd n k).comp (eS fi fg fi' fg' hw n k) := by
  apply BasedPairMap.ext; ext x
  have h0 : ∀ y, (gHom fg₂' n).1 ((gHom b n).1 y) = (gHom d n).1 ((gHom fg' n).1 y) :=
    fun y => (realHom_comm (congrArg (fun φ : B ⟶ D' => φ.f n) hbd) y).symm
  exact iter_congr _ _ _ _ h0 k x

variable [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
  [hm₂ : ∀ n, Mono (PtSSet.toSSet.map (fi₂.f n))]
  (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) (hw : fi ≫ fg' = fg ≫ fi')
  (h₂ : ∀ n, IsPushout (fg₂.f n) (fi₂.f n) (fi₂'.f n) (fg₂'.f n)) (hw₂ : fi₂ ≫ fg₂' = fg₂ ≫ fi₂')

/-- **The raw stage boundary is natural** in strict maps of squares. -/
theorem stDelta_natural (hab : fi ≫ b = a ≫ fi₂) (hcd : fi' ≫ d = c ≫ fi₂') (hbd : fg' ≫ d = b ≫ fg₂') (n t k : ℕ)
    (he : Function.Bijective (eRel t (eS fi fg fi' fg' hw n k)))
    (he₂ : Function.Bijective (eRel t (eS fi₂ fg₂ fi₂' fg₂' hw₂ n k)))
    (z : triObj D n (t + 1) k) :
    stDelta fi₂ fg₂ fi₂' fg₂' hw₂ n t k he₂ (triObjMap d n (t + 1) k z) =
      triObjMap a n t k (stDelta fi fg fi' fg' hw n t k he z) := by
  have hnat := DFunLike.congr_fun (mvDelta_natural (eS fi fg fi' fg' hw n k)
    (eS fi₂ fg₂ fi₂' fg₂' hw₂ n k) (sqPair fi fi₂ a b hab n k) (sqPair fi' fi₂' c d hcd n k) t
    (eS_sq_natural fi fg fi' fg' fi₂ fg₂ fi₂' fg₂' a b c d hw hw₂ hab hcd hbd n k) he he₂) z
  change (φA fi₂ n k (t + 1)).symm
      (mvDelta t (eS fi₂ fg₂ fi₂' fg₂' hw₂ n k) he₂ (triObjMap d n (t + 1) k z)) = _
  have hg : triObjMap d n (t + 1) k z =
      MonoidHom.toAdditive (gX (t + 2) (sqPair fi' fi₂' c d hcd n k)) z := rfl
  set w := stDelta fi fg fi' fg' hw n t k he z with hwdef
  have hw' : mvDelta t (eS fi fg fi' fg' hw n k) he z = φA fi n k (t + 1) w := by
    rw [hwdef, stDelta_apply, AddEquiv.apply_symm_apply]
  refine (φA fi₂ n k (t + 1)).symm_apply_eq.2 ?_
  refine (congrArg (mvDelta t (eS fi₂ fg₂ fi₂' fg₂' hw₂ n k) he₂) hg).trans (hnat.symm.trans ?_)
  change Additive.ofMul (fA (t + 1) (sqPair fi fi₂ a b hab n k)
    (mvDelta t (eS fi fg fi' fg' hw n k) he z).toMul) = _
  rw [hw']
  exact congrArg Additive.ofMul (φA_natural fi fi₂ a b hab n k (t + 1) w.toMul)

/-- **The corrected stage boundary is natural** in strict maps of squares. -/
theorem deltaC_natural (hab : fi ≫ b = a ≫ fi₂) (hcd : fi' ≫ d = c ≫ fi₂') (hbd : fg' ≫ d = b ≫ fg₂') (n t k : ℕ) (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2) (z : triObj D n (t + 1) k) :
    deltaC fi₂ fg₂ fi₂' fg₂' h₂ hw₂ n t k hk ht (triObjMap d n (t + 1) k z) =
      triObjMap a n t k (deltaC fi fg fi' fg' h hw n t k hk ht z) := by
  unfold deltaC
  rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
    stDelta_natural fi fg fi' fg' fi₂ fg₂ fi₂' fg₂' a b c d hw hw₂ hab hcd hbd n t k
      (stage_hyps fi fg fi' fg' h hw n t k hk ht).1 (stage_hyps fi₂ fg₂ fi₂' fg₂' h₂ hw₂ n t k hk ht).1 z]
  exact (map_zsmul (triObjMap a n t k).hom _ _).symm

theorem aux_nat (hab : fi ≫ b = a ≫ fi₂) (hcd : fi' ≫ d = c ≫ fi₂') (hbd : fg' ≫ d = b ≫ fg₂') (n t k d1 d0 : ℕ) (e1 : d1 = t + 1) (e0 : d0 = t) (hk : 3 ≤ k)
    (ht : t + 4 < 2 * k - 2)
    (b1 : triObj D n d1 k = triObj D n (t + 1) k) (b2 : triObj A n t k = triObj A n d0 k)
    (c1 : triObj D' n d1 k = triObj D' n (t + 1) k) (c2 : triObj A' n t k = triObj A' n d0 k) :
    triObjMap d n d1 k ≫ (eqToHom c1 ≫ deltaHom fi₂ fg₂ fi₂' fg₂' h₂ hw₂ n t k hk ht ≫ eqToHom c2) =
      (eqToHom b1 ≫ deltaHom fi fg fi' fg' h hw n t k hk ht ≫ eqToHom b2) ≫ triObjMap a n d0 k := by
  subst d1 d0
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext z
  exact deltaC_natural fi fg fi' fg' fi₂ fg₂ fi₂' fg₂' a b c d h hw h₂ hw₂ hab hcd hbd n t k hk ht z

/-- **The corrected boundary on the triangular groups is natural.** -/
theorem deltaG_natural (hab : fi ≫ b = a ≫ fi₂) (hcd : fi' ≫ d = c ≫ fi₂') (hbd : fg' ≫ d = b ≫ fg₂') (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) :
    triMap d q n m ≫ deltaG fi₂ fg₂ fi₂' fg₂' h₂ hw₂ q n m hp =
      deltaG fi fg fi' fg' h hw q n m hp ≫ triMap a (q - 1) n m := by
  obtain ⟨n1, n2, -⟩ := stage_numerics hp
  have hst := Vq_stage hp
  rw [deltaG_spec fi₂ fg₂ fi₂' fg₂' h₂ hw₂ q n m hp ((q + m).toNat - 3) (m - n) rfl rfl hst.1
      hst.2.1 (by unfold triG; rw [n1]) (by unfold triG; rw [n2]),
    deltaG_spec fi fg fi' fg' h hw q n m hp ((q + m).toNat - 3) (m - n) rfl rfl hst.1 hst.2.1
      (by unfold triG; rw [n1]) (by unfold triG; rw [n2])]
  exact aux_nat fi fg fi' fg' fi₂ fg₂ fi₂' fg₂' a b c d h hw h₂ hw₂ hab hcd hbd n _ _ _ _ n1 n2
    _ _ _ _ _ _

/-- **The colimit boundary is natural.** -/
theorem cdelta_natural (hab : fi ≫ b = a ≫ fi₂) (hcd : fi' ≫ d = c ≫ fi₂') (hbd : fg' ≫ d = b ≫ fg₂') (q : ℤ) (x : ToType (colimit (triFunctor D q))) :
    cdelta fi₂ fg₂ fi₂' fg₂' h₂ hw₂ q (colimMap (triNat d q) x) =
      colimMap (triNat a (q - 1)) (cdelta fi fg fi' fg' h hw q x) := by
  obtain ⟨n, m, hp, z, rfl⟩ := rep_valid D q x
  have e1 := colimMap_ι_apply (triNat d q) (vT hp) z
  have e2 := cdelta_ι fi₂ fg₂ fi₂' fg₂' h₂ hw₂ q hp (triMap d q n m z)
  have e3 := cdelta_ι fi fg fi' fg' h hw q hp z
  have e4 := colimMap_ι_apply (triNat a (q - 1)) (vT' hp) (deltaG fi fg fi' fg' h hw q n m hp z)
  have e5 := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (deltaG_natural fi fg fi' fg' fi₂ fg₂ fi₂' fg₂' a b c d h hw h₂ hw₂ hab hcd hbd q n m hp)) z
  refine ((congrArg (fun t => cdelta fi₂ fg₂ fi₂' fg₂' h₂ hw₂ q t) e1).trans e2).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => colimMap (triNat a (q - 1)) t) e3).symm
  refine Eq.trans ?_ e4.symm
  exact congrArg (fun t => colimit.ι (triFunctor A' (q - 1)) (vT' hp) t) e5

/-- **The stable boundary is natural** in strict maps of pushout squares:
`δ'_q ∘ d_* = a_* ∘ δ_q`. -/
theorem deltaSeq_natural (hab : fi ≫ b = a ≫ fi₂) (hcd : fi' ≫ d = c ≫ fi₂') (hbd : fg' ≫ d = b ≫ fg₂') (q : ℤ) (x : ToType (D.stableHomotopyGroup q)) :
    deltaSeq fi₂ fg₂ fi₂' fg₂' h₂ hw₂ q (stableHomotopyGroupMap d q x) =
      stableHomotopyGroupMap a (q - 1) (deltaSeq fi fg fi' fg' h hw q x) := by
  obtain ⟨y, rfl⟩ : ∃ y, (triColimIso D q).hom y = x :=
    ⟨(triColimIso D q).inv x, by rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl⟩
  rw [stableHomotopyGroupMap_triColimIso, deltaSeq_conj, deltaSeq_conj, stableHomotopyGroupMap_triColimIso,
    cdelta_natural fi fg fi' fg' fi₂ fg₂ fi₂' fg₂' a b c d h hw h₂ hw₂ hab hcd hbd]

omit hm hm₂ in
/-- `(i_*, -f_*)` is natural. -/
theorem phiSeq_natural (hab : fi ≫ b = a ≫ fi₂) (hac : fg ≫ c = a ≫ fg₂) (q : ℤ) (x : ToType (A.stableHomotopyGroup q)) :
    phiSeq fi₂ fg₂ q (stableHomotopyGroupMap a q x) =
      (stableHomotopyGroupMap b q (phiSeq fi fg q x).1, stableHomotopyGroupMap c q (phiSeq fi fg q x).2) := by
  refine Prod.ext ?_ ?_
  · change stableHomotopyGroupMap fi₂ q (stableHomotopyGroupMap a q x) = stableHomotopyGroupMap b q (stableHomotopyGroupMap fi q x)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp,
      ← stableHomotopyGroupMap_comp, hab]
  · change -(stableHomotopyGroupMap fg₂ q (stableHomotopyGroupMap a q x)) = stableHomotopyGroupMap c q (-(stableHomotopyGroupMap fg q x))
    rw [map_neg, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp,
      ← stableHomotopyGroupMap_comp, hac]

omit hm hm₂ in
/-- `g_* + h_*` is natural. -/
theorem psiSeq_natural (hcd : fi' ≫ d = c ≫ fi₂') (hbd : fg' ≫ d = b ≫ fg₂') (q : ℤ)
    (y : ToType (B.stableHomotopyGroup q) × ToType (C.stableHomotopyGroup q)) :
    psiSeq fi₂' fg₂' q (stableHomotopyGroupMap b q y.1, stableHomotopyGroupMap c q y.2) =
      stableHomotopyGroupMap d q (psiSeq fi' fg' q y) := by
  change stableHomotopyGroupMap fg₂' q (stableHomotopyGroupMap b q y.1) + stableHomotopyGroupMap fi₂' q (stableHomotopyGroupMap c q y.2) =
    stableHomotopyGroupMap d q (stableHomotopyGroupMap fg' q y.1 + stableHomotopyGroupMap fi' q y.2)
  rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp,
    ← stableHomotopyGroupMap_comp, ← stableHomotopyGroupMap_comp, ← stableHomotopyGroupMap_comp, hcd, hbd]

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
