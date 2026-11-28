module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitMapHomotopyGroup
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitOmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The naive isomorphisms `π_q^{seq} U E ≅ π_q^{seq} U R^∞ E`

For the level-Kan `E` receiving a level weak `F_0 K ⟶ E`:

* `Lm W n : |U (R W)_n| ⟶ Ω |U W_{n+1}|` (`Lc`, the pointed `theta`, the realized Kan
  loop evaluation `ev`) and `Lam' = lshift ∘ (Lm)_*`;
* `susp_eq`: the suspension of `U Z` is `Lam' ∘ (r_Z)_*` (`suspMap_eq_lshift`, `alpha_eq`,
  `adjStruct_thetaP`, `rMap_level`); `Lam'_nat`: naturality in `W` (`Lc_natural`, `thetaP_natural`,
  `ev_natural`, `lshift_natural`);
* `D q j k`: the stable class of a stage-`j` representative, stage by stage through `Lam'`;
  `D_trans`: compatibility with the tower transitions `R^j(r_E)` (`cmpR_natural`);
  `D_class`: `(U ι)_*` sends `D q j k z` to the class of `ι_j z` (`alpha_beta_piAgree`: the
  twisted map `r_{R^{j+1}E}` and the transition agree on classes);
* **`piSeq_rInfι_iso`**: `π_q^{seq}(U ι) : π_q^{seq} U E ⟶ π_q^{seq} U R^∞ E` is an isomorphism for every
  `q` (surjectivity: every colimit class is a stage class; injectivity: `R^∞ E` is `Ω`,
  `bijective_colimit_ι_of_isOmegaSpectrum`, `exists_stage_eq`);
* **`rInfι_WOmega`**: `E ⟶ R^∞ E ∈ W_Ω` (`WOmega_of_piSeq`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RInfPiSeq

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter StableAdams.ConnectiveComplexKTheory.SymStab.TowerPi

attribute [-instance] CategoryTheory.catToReflQuiver

lemma hπMap_one (r : ℕ) {W W' : PtTop.{0}} (g : W ⟶ W') : hπMap (r + 1) g 1 = 1 :=
  congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => g.map_pt))

/-- Composition of level maps on realized homotopy groups. -/
lemma hm (r n : ℕ) {A B C : SymmetricSpectrum} (g : A ⟶ B) (h : B ⟶ C) (z : hπ r (rp ((Lv n).obj A))) :
    hπMap r (rmap ((Lv n).map h)) (hπMap r (rmap ((Lv n).map g)) z) =
      hπMap r (rmap ((Lv n).map (g ≫ h))) z :=
  (hπMap_comp r _ _ z).symm.trans
    (hπMap_congr r ((rmap_comp _ _).symm.trans (congrArg rmap ((Lv n).map_comp g h).symm)) z)

/-- `|U (R W)_n| ⟶ Ω |U W_{n+1}|`. -/
def Lm (W : SymmetricSpectrum) (n : ℕ) :
    rp ((Lv n).obj ((ihom F1C).obj W)) ⟶ PtTop.loop (rp ((Lv (n + 1)).obj W)) :=
  rmap (PointedSSet.toSimplicialPointed.map (Lc n W).hom ≫ thetaP ((evSpectrum (n + 1)).obj W)) ≫
    ev (PointedSSet.toSimplicialPointed.obj ((evSpectrum (n + 1)).obj W))

/-- The loop-shifted adjunct `π_{k+1} |U (R W)_n| → π_{k+2} |U W_{n+1}|`. -/
def Lam' (W : SymmetricSpectrum) (n k : ℕ) (a : hπ (k + 1) (rp ((Lv n).obj ((ihom F1C).obj W)))) :
    hπ (k + 2) (rp ((Lv (n + 1)).obj W)) :=
  lshift k _ (hπMap (k + 1) (Lm W n) a)

lemma curry_fact (Z : SymmetricSpectrum) (n : ℕ) :
    PtSSet.curryEquiv ((forgetSeq.obj Z).σ n) =
      PointedSSet.toSimplicialPointed.map ((evSpectrum n).map (rMap Z)) ≫
        (PointedSSet.toSimplicialPointed.map (Lc n Z).hom ≫ thetaP ((evSpectrum (n + 1)).obj Z)) := by
  rw [← adjStruct_thetaP, ← rMap_level n Z, Functor.map_comp, Category.assoc]

lemma alpha_fact (Z : SymmetricSpectrum) (n : ℕ) :
    (forgetSeq.obj Z).alphaHom n = rmap ((Lv n).map (rMap Z)) ≫ Lm Z n :=
  (Qs.alpha_eq _ n).trans ((congrArg (fun x => rmap x ≫ ev _) (curry_fact Z n)).trans
    ((congrArg (· ≫ ev _) (rmap_comp _ _)).trans (Category.assoc _ _ _)))

/-- **The suspension of `U Z` is `Lam' ∘ (r_Z)_*`.** -/
lemma susp_eq (Z : SymmetricSpectrum) (n k : ℕ) (a : hπ (k + 1) (rp ((Lv n).obj Z))) :
    (forgetSeq.obj Z).suspMap n (k + 1) a = Lam' Z n k (hπMap (k + 1) (rmap ((Lv n).map (rMap Z))) a) :=
  (suspMap_eq_lshift (forgetSeq.obj Z) n k a).trans (congrArg (lshift k _)
    ((hπMap_congr _ (alpha_fact Z n) a).trans (hπMap_comp _ _ _ a)))

lemma key_nat {W W' : SymmetricSpectrum} (g : W ⟶ W') (n : ℕ) :
    PointedSSet.toSimplicialPointed.map ((evSpectrum n).map ((ihom F1C).map g)) ≫
        (PointedSSet.toSimplicialPointed.map (Lc n W').hom ≫ thetaP ((evSpectrum (n + 1)).obj W')) =
      (PointedSSet.toSimplicialPointed.map (Lc n W).hom ≫ thetaP ((evSpectrum (n + 1)).obj W)) ≫
        PtSSet.mapObjMap (PointedSSet.toSimplicialPointed.map ((evSpectrum (n + 1)).map g)) := by
  rw [← Category.assoc, ← Functor.map_comp, Lc_natural, Functor.map_comp, Category.assoc,
    thetaP_natural, Category.assoc]

lemma Lm_nat {W W' : SymmetricSpectrum} (g : W ⟶ W') (n : ℕ) :
    rmap ((Lv n).map ((ihom F1C).map g)) ≫ Lm W' n =
      Lm W n ≫ PtTop.loopMap (rmap ((Lv (n + 1)).map g)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ev _) (rmap_comp _ _).symm).trans
    ((congrArg (fun x => rmap x ≫ ev _) (key_nat g n)).trans
      ((congrArg (· ≫ ev _) (rmap_comp _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (rmap (PointedSSet.toSimplicialPointed.map (Lc n W).hom ≫
          thetaP ((evSpectrum (n + 1)).obj W)) ≫ ·)
          (ev_natural (PointedSSet.toSimplicialPointed.map ((evSpectrum (n + 1)).map g)))).trans
          (Category.assoc _ _ _).symm)))))

/-- **Naturality of `Lam'`.** -/
lemma Lam'_nat {W W' : SymmetricSpectrum} (g : W ⟶ W') (n k : ℕ)
    (a : hπ (k + 1) (rp ((Lv n).obj ((ihom F1C).obj W)))) :
    Lam' W' n k (hπMap (k + 1) (rmap ((Lv n).map ((ihom F1C).map g))) a) =
      hπMap (k + 2) (rmap ((Lv (n + 1)).map g)) (Lam' W n k a) :=
  (congrArg (lshift k _) ((hπMap_comp _ _ _ a).symm.trans ((hπMap_congr _ (Lm_nat g n) a).trans
    (hπMap_comp _ _ _ a)))).trans (lshift_natural k _ _)

lemma cmp_beta (E : SymmetricSpectrum) (j : ℕ) :
    rTrans E (j + 1) ≫ (cmpR (j + 1) E).inv = (cmpR j E).inv ≫ (ihom F1C).map (rTrans E j) := by
  have h : (ihom F1C).map (rTrans E j) ≫ (cmpR (j + 1) E).hom = (cmpR j E).hom ≫ rTrans E (j + 1) :=
    cmpR_natural j (rMap E)
  symm
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma rMap_step (r n : ℕ) {A B : SymmetricSpectrum} (g : A ⟶ B) (z : hπ r (rp ((Lv n).obj A))) :
    hπMap r (rmap ((Lv n).map (rMap A ≫ (ihom F1C).map g))) z =
      hπMap r (rmap ((Lv n).map (rMap B))) (hπMap r (rmap ((Lv n).map g)) z) :=
  (congrArg (fun x => hπMap r (rmap ((Lv n).map x)) z) (rMap_nat g).symm).trans (hm r n g (rMap B) z).symm

private lemma step_aux (n r : ℕ) {P0 P1 P2 Q : SymmetricSpectrum}
    (c0 : (ihom F1C).obj P0 ≅ P1) (c1 : (ihom F1C).obj P1 ≅ P2) (t0 : P0 ⟶ P1) (t1 : P1 ⟶ P2)
    (i0 : P0 ⟶ Q) (i1 : P1 ⟶ Q) (hw : t0 ≫ i1 = i0)
    (cb : t1 ≫ c1.inv = c0.inv ≫ (ihom F1C).map t0) (z : hπ (r + 1) (rp ((Lv n).obj P1)))
    (hpa' : hπMap (r + 1) (rmap ((Lv n).map (rMap P1 ≫ c1.hom))) z =
      hπMap (r + 1) (rmap ((Lv n).map t1)) z) :
    hπMap (r + 1) (rmap ((Lv n).map ((ihom F1C).map i0))) (hπMap (r + 1) (rmap ((Lv n).map c0.inv)) z) =
      hπMap (r + 1) (rmap ((Lv n).map (rMap Q))) (hπMap (r + 1) (rmap ((Lv n).map i1)) z) := by
  have m1 : c0.inv ≫ (ihom F1C).map i0 = (t1 ≫ c1.inv) ≫ (ihom F1C).map i1 := by
    have hw' : (ihom F1C).map i0 = (ihom F1C).map t0 ≫ (ihom F1C).map i1 :=
      (congrArg (ihom F1C).map hw.symm).trans ((ihom F1C).map_comp _ _)
    exact (congrArg (c0.inv ≫ ·) hw').trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (ihom F1C).map i1) cb.symm))
  have m2 : rMap P1 ≫ (ihom F1C).map i1 = ((rMap P1 ≫ c1.hom) ≫ c1.inv) ≫ (ihom F1C).map i1 := by
    rw [Category.assoc (rMap _), Iso.hom_inv_id, Category.comp_id]
  have c1' := hm (r + 1) n c0.inv ((ihom F1C).map i0) z
  have c2 := hm (r + 1) n (t1 ≫ c1.inv) ((ihom F1C).map i1) z
  have c3 := hm (r + 1) n t1 c1.inv z
  have c4 := hm (r + 1) n (rMap P1 ≫ c1.hom) c1.inv z
  have c5 := hm (r + 1) n ((rMap P1 ≫ c1.hom) ≫ c1.inv) ((ihom F1C).map i1) z
  refine c1'.trans ?_
  refine (congrArg (fun x => hπMap (r + 1) (rmap ((Lv n).map x)) z) m1).trans ?_
  refine c2.symm.trans ?_
  refine (congrArg (hπMap (r + 1) (rmap ((Lv n).map ((ihom F1C).map i1)))) c3.symm).trans ?_
  refine (congrArg (fun w => hπMap (r + 1) (rmap ((Lv n).map ((ihom F1C).map i1)))
    (hπMap (r + 1) (rmap ((Lv n).map c1.inv)) w)) hpa'.symm).trans ?_
  refine (congrArg (hπMap (r + 1) (rmap ((Lv n).map ((ihom F1C).map i1)))) c4).trans ?_
  refine c5.trans ?_
  refine (congrArg (fun x => hπMap (r + 1) (rmap ((Lv n).map x)) z) m2.symm).trans ?_
  exact rMap_step (r + 1) n i1 z

variable (E : SymmetricSpectrum) (q : ℤ)

/-- The stable class of a stage-`j` representative. -/
def D : ∀ (j k : ℕ), hπ (stableS0 q + k + 2) (rp ((Lv (stableN0 q + k)).obj ((Rpow j).obj E))) →
    (forgetSeq.obj E).stableHomotopyGroup q
  | 0, k, z => ιS q (forgetSeq.obj E) k z
  | j + 1, k, z => D j (k + 1) (Lam' ((Rpow j).obj E) (stableN0 q + k) (stableS0 q + k + 1)
      (hπMap _ (rmap ((Lv _).map (cmpR j E).inv)) z))

private lemma D_succ (j k : ℕ)
    (z : hπ (stableS0 q + k + 2) (rp ((Lv (stableN0 q + k)).obj ((Rpow (j + 1)).obj E)))) :
    D E q (j + 1) k z = D E q j (k + 1) (Lam' ((Rpow j).obj E) (stableN0 q + k) (stableS0 q + k + 1)
      (hπMap _ (rmap ((Lv _).map (cmpR j E).inv)) z)) :=
  rfl

/-- **`D` is compatible with the tower transitions.** -/
theorem D_trans : ∀ (j k : ℕ) (z : hπ (stableS0 q + k + 2) (rp ((Lv (stableN0 q + k)).obj ((Rpow j).obj E)))),
    D E q (j + 1) k (hπMap _ (rmap ((Lv _).map (rTrans E j))) z) = D E q j k z := by
  intro j
  induction j with
  | zero =>
    intro k z
    have e1 : hπMap _ (rmap ((Lv (stableN0 q + k)).map (cmpR 0 E).inv))
        (hπMap _ (rmap ((Lv (stableN0 q + k)).map (rTrans E 0))) z) =
        hπMap (stableS0 q + k + 1 + 1) (rmap ((Lv (stableN0 q + k)).map (rMap E))) z :=
      (hπMap_congr _ ((congrArg rmap ((Lv (stableN0 q + k)).map_id _)).trans (rmap_id0 _)) _).trans
        (hπMap_id _ _ _)
    exact (D_succ E q 0 k _).trans ((congrArg (ιS q (forgetSeq.obj E) (k + 1))
      ((congrArg (Lam' E (stableN0 q + k) (stableS0 q + k + 1)) e1).trans
        (susp_eq E (stableN0 q + k) (stableS0 q + k + 1) z).symm)).trans (ιS_succ q (forgetSeq.obj E) k z))
  | succ j ih =>
    intro k z
    have e : hπMap _ (rmap ((Lv (stableN0 q + k)).map (cmpR (j + 1) E).inv))
        (hπMap _ (rmap ((Lv (stableN0 q + k)).map (rTrans E (j + 1)))) z) =
        hπMap _ (rmap ((Lv (stableN0 q + k)).map ((ihom F1C).map (rTrans E j))))
          (hπMap _ (rmap ((Lv (stableN0 q + k)).map (cmpR j E).inv)) z) :=
      (hm _ _ _ _ z).trans ((congrArg (fun x => hπMap _ (rmap ((Lv (stableN0 q + k)).map x)) z)
        (cmp_beta E j)).trans (hm _ _ _ _ z).symm)
    exact (D_succ E q (j + 1) k _).trans ((congrArg (D E q (j + 1) (k + 1))
      ((congrArg (Lam' ((Rpow (j + 1)).obj E) (stableN0 q + k) (stableS0 q + k + 1)) e).trans
        (Lam'_nat _ _ _ _))).trans ((ih (k + 1) _).trans (D_succ E q j k z).symm))

variable (K : PointedSSet.{0}) (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E) (hf : levelW f)
  (hE : IsLevelKan E)

include hf hE in
/-- The twisted step: on classes, `ι_{j+1} ≫ r_{R^∞ E}` and `cmpR⁻¹ ≫ R(ι_j)` agree. -/
theorem step_agree (n r j : ℕ) (z : hπ (r + 1) (rp ((Lv n).obj ((Rpow (j + 1)).obj E)))) :
    hπMap _ (rmap ((Lv n).map ((ihom F1C).map (colimit.ι (rTower E) j))))
        (hπMap _ (rmap ((Lv n).map (cmpR j E).inv)) z) =
      hπMap _ (rmap ((Lv n).map (rMap (RInf E))))
        (hπMap _ (rmap ((Lv n).map (colimit.ι (rTower E) (j + 1)))) z) := by
  have hpa := hπ_of_piAgree (alpha_beta_piAgree E K f hf hE j) n r z
  have hpa' : hπMap _ (rmap ((Lv n).map (rMap ((Rpow (j + 1)).obj E) ≫ (cmpR (j + 1) E).hom))) z =
      hπMap _ (rmap ((Lv n).map (rTrans E (j + 1)))) z :=
    (congrArg (fun x => hπMap _ (rmap ((Lv n).map x)) z) (alphaT_app E (j + 1))).symm.trans
      (hpa.trans (congrArg (fun x => hπMap _ (rmap ((Lv n).map x)) z) (betaT_app E (j + 1))))
  have hw : rTrans E j ≫ colimit.ι (rTower E) (j + 1) = colimit.ι (rTower E) j := by
    rw [← rTower_map_succ]; exact colimit.w _ _
  exact step_aux n r (Q := RInf E) (cmpR j E) (cmpR (j + 1) E) (rTrans E j) (rTrans E (j + 1))
    (colimit.ι (rTower E) j) (colimit.ι (rTower E) (j + 1)) hw (cmp_beta E j) z hpa'

include hf hE in
/-- **`(U ι)_*` sends `D q j k z` to the class of `ι_j z`.** -/
theorem D_class : ∀ (j k : ℕ) (z : hπ (stableS0 q + k + 2) (rp ((Lv (stableN0 q + k)).obj ((Rpow j).obj E)))),
    stableHomotopyGroupMap (forgetSeq.map (rInfι E)) q (D E q j k z) =
      ιS q (forgetSeq.obj (RInf E)) k (hπMap _ (rmap ((Lv _).map (colimit.ι (rTower E) j))) z) := by
  intro j
  induction j with
  | zero =>
    intro k z
    exact stableHomotopyGroupMap_ιS q (forgetSeq.map (rInfι E)) k z
  | succ j ih =>
    intro k z
    refine (congrArg (fun x => stableHomotopyGroupMap (forgetSeq.map (rInfι E)) q x) (D_succ E q j k z)).trans
      ((ih (k + 1) _).trans ?_)
    refine (congrArg (ιS q (forgetSeq.obj (RInf E)) (k + 1)) ?_).trans (ιS_succ q (forgetSeq.obj (RInf E)) k _)
    exact (Lam'_nat (colimit.ι (rTower E) j) (stableN0 q + k) (stableS0 q + k + 1) _).symm.trans
      ((congrArg (Lam' (RInf E) (stableN0 q + k) (stableS0 q + k + 1))
        (step_agree E K f hf hE (stableN0 q + k) (stableS0 q + k + 1) j z)).trans
        (susp_eq (RInf E) (stableN0 q + k) (stableS0 q + k + 1) _).symm)

/-- Iterated transitions. -/
theorem D_map_zero (k : ℕ) : ∀ (m : ℕ)
    (z : hπ (stableS0 q + k + 2) (rp ((Lv (stableN0 q + k)).obj ((Rpow 0).obj E)))),
    D E q m k (hπMap _ (rmap ((Lv _).map ((rTower E).map (homOfLE (Nat.zero_le m))))) z) =
      D E q 0 k z := by
  intro m
  induction m with
  | zero =>
    intro z
    have e : (rTower E).map (homOfLE (Nat.zero_le 0)) = 𝟙 _ := by
      rw [show (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0) = 𝟙 0 from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id]
    exact congrArg (D E q 0 k) ((hπMap_congr _ ((congrArg (fun x => rmap ((Lv (stableN0 q + k)).map x)) e).trans
      ((congrArg rmap ((Lv (stableN0 q + k)).map_id _)).trans (rmap_id0 _))) z).trans (hπMap_id _ _ z))
  | succ m ih =>
    intro z
    have e : (rTower E).map (homOfLE (Nat.zero_le (m + 1))) =
        (rTower E).map (homOfLE (Nat.zero_le m)) ≫ rTrans E m := by
      rw [show (homOfLE (Nat.zero_le (m + 1)) : (0 : ℕ) ⟶ m + 1) =
          homOfLE (Nat.zero_le m) ≫ homOfLE (Nat.le_succ m) from Subsingleton.elim _ _,
        Functor.map_comp, rTower_map_succ]
      rfl
    exact (congrArg (D E q (m + 1) k) ((congrArg (fun x => hπMap _ (rmap ((Lv (stableN0 q + k)).map x)) z) e).trans
      (hm _ _ _ _ z).symm)).trans ((D_trans E q m k _).trans (ih z))

include hf hE in
/-- **The naive isomorphisms `π_q^{seq} U E ≅ π_q^{seq} U R^∞ E`.** -/
theorem piSeq_rInfι_iso : IsIso ((piSeq q).map (rInfι E)) := by
  change IsIso (stableHomotopyGroupMap (forgetSeq.map (rInfι E)) q)
  rw [ConcreteCategory.isIso_iff_bijective]
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{0}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have hkan : ∀ n j, SSet.KanComplex (PtSSet.toSSet.obj ((rTower E ⋙ Lv n).obj j)) := fun n j =>
    kanComplex_of_isLevelKan (Rpow_isLevelKan j hE) n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨k, y, rfl⟩ := Concrete.colimit_exists_rep ((forgetSeq.obj E).stableDiagram q) a
    have := hkan (stableN0 q + k)
    have ha' := (D_class E q K f hf hE 0 k (Additive.toMul y)).symm.trans ha
    have hY := bijective_colimit_ι_of_isOmegaSpectrum (RInfFibrant.RInf_omega E K f hf hE) q k
    have h1 : hπMap _ (rmap ((Lv (stableN0 q + k)).map (colimit.ι (rTower E) 0))) (Additive.toMul y) = 1 :=
      Additive.ofMul.injective (hY.1 (ha'.trans (map_zero _).symm))
    have h2 : hπMap _ (rmap (colimit.ι (rTower E ⋙ Lv (stableN0 q + k)) 0)) (Additive.toMul y) =
        hπMap _ (rmap (colimit.ι (rTower E ⋙ Lv (stableN0 q + k)) 0)) 1 :=
      (hπMap_congr _ (congrArg rmap (ι_preservesColimitIso_hom (Lv (stableN0 q + k)) (rTower E) 0).symm) _).trans
        ((hπMap_congr _ (rmap_comp _ _) _).trans ((hπMap_comp _ _ _ _).trans
          ((congrArg _ h1).trans ((hπMap_one _ _).trans (hπMap_one _ _).symm))))
    obtain ⟨m, h0m, hm'⟩ := exists_stage_eq _ (rTower E ⋙ Lv (stableN0 q + k)) _ _ h2
    have e := (D_map_zero E q k m (Additive.toMul y)).symm.trans
      ((congrArg (D E q m k) hm').trans (D_map_zero E q k m 1))
    exact e.trans (map_zero _)
  · intro b
    obtain ⟨k, y, rfl⟩ := Concrete.colimit_exists_rep ((forgetSeq.obj (RInf E)).stableDiagram q) b
    have := hkan (stableN0 q + k)
    obtain ⟨j, z, hz⟩ := exists_stage_rep _ (rTower E ⋙ Lv (stableN0 q + k))
      (hπMap _ (rmap (preservesColimitIso (Lv (stableN0 q + k)) (rTower E)).hom) (Additive.toMul y))
    refine ⟨D E q j k z, (D_class E q K f hf hE j k z).trans ?_⟩
    have e : hπMap _ (rmap ((Lv (stableN0 q + k)).map (colimit.ι (rTower E) j))) z = Additive.toMul y :=
      (hπMap_congr _ (congrArg rmap (ι_preservesColimitIso_inv (Lv (stableN0 q + k)) (rTower E) j).symm) z).trans
        ((hπMap_congr _ (rmap_comp _ _) z).trans ((hπMap_comp _ _ _ z).trans ((congrArg _ hz).trans
          ((hπMap_comp _ _ _ _).symm.trans ((hπMap_congr _ ((rmap_comp _ _).symm.trans
            ((congrArg rmap (Iso.hom_inv_id _)).trans (rmap_id0 _))) _).trans (hπMap_id _ _ _))))))
    exact congrArg (fun u => colimit.ι ((forgetSeq.obj (RInf E)).stableDiagram q) k (Additive.ofMul u)) e

include hf hE in
/-- **`E ⟶ R^∞ E` is a stable equivalence `W_Ω`.** -/
theorem rInfι_WOmega : WOmega (rInfι E) :=
  WOmega_of_piSeq _ fun q => piSeq_rInfι_iso E q K f hf hE

end StableAdams.ConnectiveComplexKTheory.SymStab.RInfPiSeq
