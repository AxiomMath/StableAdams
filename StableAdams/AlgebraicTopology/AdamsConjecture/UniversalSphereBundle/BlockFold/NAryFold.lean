module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.PartialFoldAllRanks
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.PartialFoldPositiveRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockRetraction
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.BinaryFoldQuotient
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.Localization
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FoldSymmetry
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general block fold `𝐧 → 𝟏` on the actual rigid bars and strict quotient fibres

For every `n` and grade `I : Fin n → ℕ` (all ranks, including zero; `n = 0` included):

* `rkSum` (`rkSum (n+1) I = i₀ + rkSum n (tail I)`), `le_rkSum`: the folded rank;
* **`smashIt`**: the iterated actual block smash `∏_t 𝕊^{i_t} → 𝕊^{Σ i_t}` (`x₀ ∧ (x₁ ∧ (⋯ ∧ pt))`), continuous, with
  `smashIt_base` (basepoints to the basepoint) and **`smashIt_base_of_pos`** (a positive-rank coordinate at the basepoint
  absorbs);
* **`blockIt`**: the iterated actual block sum `∏_t GL_{i_t} →* GL_{Σ i_t}`, continuous, and **`smashIt_act`**: the block smash
  is equivariant along the block sum;
* **`barFoldN : E_I^{𝐧}(𝐧) ⟶ E_{(Σ I)}(𝟏)`**, `baseFoldN`, with strict zero-section
  (`barFoldN_zsec`) and fibre (`barFoldN_fib`) squares;
* `incl_barFoldN_of_pos`, **`collapseUnion_le_preimage_foldN`**: the general fold of a piece `E_T`
  omitting a positive-rank coordinate is the zero section, so the fold carries the collapse union
  `L_𝐧` into the zero section;
* `singFoldN`, `fibreW_le_preimage_foldN`, `wFoldN`, **`qfFoldN : QF_I ⟶ QF_{(Σ I)}`**: the general
  fold of strict quotient fibres;
* `sigSplit`, **`sigEq : Σ_t Fin i_t ≃ Fin (Σ i_t)`**, `sigEq_symm_castAdd`, `sigEq_symm_natAdd`, **`csOf_smashIt`**: the iterated
  block smash is the concatenation of coordinates along the canonical block equivalence;
* `foldNSigma`, `hinf_foldN`, `hfin_foldN`, `rkSum_eq_zero`, **`weq_real_qfFoldN`**: the realized general fold of strict
  quotient fibres is a cubical weak equivalence for every `n` and every grade (`weq_real_of_sigma`; all-zero grades
  via `weq_real_of_allZero`).
-/

open StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### The iterated block smash and block sum -/

/-- The folded rank `Σ_t i_t`, by recursion on the first coordinate. -/
def rkSum : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, I => I 0 + rkSum n (fun t => I t.succ)

theorem le_rkSum : ∀ (n : ℕ) (I : Fin n → ℕ) (t : Fin n), I t ≤ rkSum n I
  | 0, _, t => t.elim0
  | n + 1, I, t => by
    refine Fin.cases ?_ (fun t => ?_) t
    · exact Nat.le_add_right _ _
    · exact (le_rkSum n (fun t => I t.succ) t).trans (Nat.le_add_left _ _)

/-- **The iterated actual block smash.** -/
def smashIt : (n : ℕ) → (I : Fin n → ℕ) → (∀ t, SphT (I t)) → SphT (rkSum n I)
  | 0, _, _ => sphBase 0
  | n + 1, I, x => tT (I 0) (rkSum n (fun t => I t.succ)) (x 0, smashIt n (fun t => I t.succ) (fun t => x t.succ))

theorem continuous_smashIt : ∀ (n : ℕ) (I : Fin n → ℕ), Continuous (smashIt n I)
  | 0, _ => continuous_const
  | n + 1, I => (continuous_tT _ _).comp ((continuous_apply 0).prodMk
      ((continuous_smashIt n (fun t => I t.succ)).comp (continuous_pi fun t => continuous_apply t.succ)))

theorem smashIt_base : ∀ (n : ℕ) (I : Fin n → ℕ), smashIt n I (fun t => sphBase (I t)) = sphBase (rkSum n I)
  | 0, _ => rfl
  | n + 1, I => by
    change tT (I 0) _ (sphBase (I 0), smashIt n (fun t => I t.succ) (fun t => sphBase (I t.succ))) = _
    rw [smashIt_base n (fun t => I t.succ), tT_base]
    rfl

/-- **A positive-rank coordinate at the basepoint absorbs the block smash.** -/
theorem smashIt_base_of_pos : ∀ (n : ℕ) (I : Fin n → ℕ) (x : ∀ t, SphT (I t)) (w : Fin n), 0 < I w →
    x w = sphBase (I w) → smashIt n I x = sphBase (rkSum n I)
  | 0, _, _, w, _, _ => w.elim0
  | n + 1, I, x, w, hw, hx => by
    refine Fin.cases (motive := fun w => 0 < I w → x w = sphBase (I w) → smashIt (n + 1) I x = sphBase (rkSum (n + 1) I))
      (fun hw hx => ?_) (fun w hw hx => ?_) w hw hx
    · change tT (I 0) _ (x 0, _) = _
      rw [hx]
      exact tT_base_left _ _ hw _
    · change tT (I 0) _ (x 0, smashIt n (fun t => I t.succ) (fun t => x t.succ)) = _
      rw [smashIt_base_of_pos n (fun t => I t.succ) (fun t => x t.succ) w hw hx]
      exact tT_base_right _ _ (lt_of_lt_of_le hw (le_rkSum n (fun t => I t.succ) w)) _

/-- The tail of a family of labels. -/
def tailHom {n : ℕ} (I : Fin (n + 1) → ℕ) : (∀ t : Fin (n + 1), MatrixUnits (I t)) →* ∀ t : Fin n, MatrixUnits (I t.succ) :=
  MonoidHom.pi fun t => Pi.evalMonoidHom (fun t => MatrixUnits (I t)) t.succ

/-- **The iterated actual block sum.** -/
def blockIt : (n : ℕ) → (I : Fin n → ℕ) → (∀ t, MatrixUnits (I t)) →* MatrixUnits (rkSum n I)
  | 0, _ => 1
  | n + 1, I => (blockUnits (I 0) (rkSum n (fun t => I t.succ))).comp
      ((Pi.evalMonoidHom (fun t => MatrixUnits (I t)) 0).prod ((blockIt n (fun t => I t.succ)).comp (tailHom I)))

theorem continuous_blockIt : ∀ (n : ℕ) (I : Fin n → ℕ), Continuous (blockIt n I)
  | 0, _ => continuous_const
  | n + 1, I => (continuous_blockUnits _ _).comp ((continuous_apply 0).prodMk
      ((continuous_blockIt n (fun t => I t.succ)).comp (continuous_pi fun t => continuous_apply t.succ)))

/-- **The block smash is equivariant along the block sum.** -/
theorem smashIt_act : ∀ (n : ℕ) (I : Fin n → ℕ) (x : ∀ t, SphT (I t)) (g : ∀ t, MatrixUnits (I t)),
    smashIt n I (fun t => (sphGL (I t)).act (x t) (g t)) = (sphGL (rkSum n I)).act (smashIt n I x) (blockIt n I g)
  | 0, _, _, _ => Subsingleton.elim (α := PUnit) _ _
  | n + 1, I, x, g => by
    change tT (I 0) _ ((sphGL (I 0)).act (x 0) (g 0),
        smashIt n (fun t => I t.succ) (fun t => (sphGL (I t.succ)).act (x t.succ) (g t.succ))) = _
    rw [smashIt_act n (fun t => I t.succ) (fun t => x t.succ) (fun t => g t.succ)]
    exact tT_actGL (I 0) _ (g 0, blockIt n (fun t => I t.succ) (fun t => g t.succ)) (x 0, _)

/-- Splitting off the first coordinate block. -/
def sigSplit {n : ℕ} (I : Fin (n + 1) → ℕ) : (Σ t : Fin (n + 1), Fin (I t)) ≃ Fin (I 0) ⊕ (Σ t : Fin n, Fin (I t.succ)) where
  toFun p := Fin.cases (motive := fun t : Fin (n + 1) => Fin (I t) → Fin (I 0) ⊕ (Σ t : Fin n, Fin (I t.succ)))
    (fun k => Sum.inl k) (fun t k => Sum.inr ⟨t, k⟩) p.1 p.2
  invFun := Sum.elim (fun k => ⟨0, k⟩) (fun p => ⟨p.1.succ, p.2⟩)
  left_inv := by
    rintro ⟨t, k⟩
    induction t using Fin.cases <;> rfl
  right_inv := by
    rintro (k | ⟨t, k⟩) <;> rfl

/-- **The concatenation of coordinate blocks** `Σ_t Fin i_t ≃ Fin (Σ_t i_t)`. -/
def sigEq : (m : ℕ) → (J : Fin m → ℕ) → (Σ t : Fin m, Fin (J t)) ≃ Fin (rkSum m J)
  | 0, J => Equiv.equivOfIsEmpty (Σ t : Fin 0, Fin (J t)) (Fin 0)
  | m + 1, J => ((sigSplit J).trans (Equiv.sumCongr (Equiv.refl _) (sigEq m fun t => J t.succ))).trans finSumFinEquiv

theorem sigEq_symm_castAdd (m : ℕ) (J : Fin (m + 1) → ℕ) (i : Fin (J 0)) :
    (sigEq (m + 1) J).symm (Fin.castAdd (rkSum m fun t => J t.succ) i) = ⟨0, i⟩ := by
  change (sigSplit J).symm ((Equiv.sumCongr (Equiv.refl _) (sigEq m fun t => J t.succ)).symm
    (finSumFinEquiv.symm (Fin.castAdd (rkSum m fun t => J t.succ) i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem sigEq_symm_natAdd (m : ℕ) (J : Fin (m + 1) → ℕ) (i : Fin (rkSum m fun t => J t.succ)) :
    (sigEq (m + 1) J).symm (Fin.natAdd (J 0) i) =
      ⟨((sigEq m fun t => J t.succ).symm i).1.succ, ((sigEq m fun t => J t.succ).symm i).2⟩ := by
  change (sigSplit J).symm ((Equiv.sumCongr (Equiv.refl _) (sigEq m fun t => J t.succ)).symm
    (finSumFinEquiv.symm (Fin.natAdd (J 0) i))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- **The iterated block smash is the concatenation of coordinates.** -/
theorem csOf_smashIt : ∀ (m : ℕ) (J : Fin m → ℕ) (x : ∀ t, SphT (J t)) (vec : ∀ t, Fin (J t) → ℂ),
    (∀ t, csOf (J t) (x t) = (vec t : OnePoint _)) →
      csOf (rkSum m J) (smashIt m J x) =
        ((fun j => vec ((sigEq m J).symm j).1 ((sigEq m J).symm j).2 : Fin (rkSum m J) → ℂ) : OnePoint _)
  | 0, J, x, vec, _ => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (csOf_ne_infty_zero (i := rkSum 0 J) rfl (smashIt 0 J x))
    rw [← hw]
    exact congrArg OnePoint.some (funext fun j => j.elim0)
  | m + 1, J, x, vec, h => by
    change csOf (J 0 + rkSum m fun t => J t.succ) (tT (J 0) _ (x 0, smashIt m (fun t => J t.succ) (fun t => x t.succ))) = _
    rw [csOf_tT, h 0, csOf_smashIt m (fun t => J t.succ) (fun t => x t.succ) (fun t => vec t.succ) (fun t => h t.succ),
      csSmash_coe]
    refine congrArg OnePoint.some (funext fun j => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact (congrArg (fun p : Σ t, Fin (J t) => vec p.1 p.2) (sigEq_symm_castAdd m J i)).symm
    · rw [Fin.append_right]
      exact (congrArg (fun p : Σ t, Fin (J t) => vec p.1 p.2) (sigEq_symm_natAdd m J i)).symm

theorem rkSum_eq_zero : ∀ (m : ℕ) (J : Fin m → ℕ), (∀ t, J t = 0) → rkSum m J = 0
  | 0, _, _ => rfl
  | m + 1, J, h => by
    change J 0 + rkSum m (fun t => J t.succ) = 0
    rw [h 0, rkSum_eq_zero m _ fun t => h t.succ]

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

end

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero OnePoint

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### The general fold of the actual rigid bars -/

variable (n : ℕ) (I : Fin n → ℕ)

/-- The folded grade `(Σ I)`. -/
abbrev foldNI : Fin 1 → ℕ := fun _ => rkSum n I

/-- **The fibre map of the general fold.** -/
def foldNX (x : FibX n I Finset.univ) : FibX 1 (foldNI n I) Finset.univ :=
  fun t => ⟨smashIt n I (fun s => (x s).1), mem_sphSet_univ t _ _⟩

theorem continuous_foldNX : Continuous (foldNX n I) :=
  continuous_pi fun _ => Continuous.subtype_mk ((continuous_smashIt n I).comp
    (continuous_pi fun s => (continuous_apply s).subtype_val)) _

/-- The group map of the general fold. -/
def foldNGrp : (∀ t, MatrixUnits (I t)) × GLPlus n I →* (∀ _ : Fin 1, MatrixUnits (rkSum n I)) × GLPlus 1 (foldNI n I) :=
  (MonoidHom.pi fun _ => blockIt n I).prodMap 1

theorem continuous_foldNGrp : Continuous (foldNGrp n I) := by
  change Continuous fun g : (∀ t, MatrixUnits (I t)) × GLPlus n I =>
    ((fun _ : Fin 1 => blockIt n I g.1), (1 : GLPlus 1 (foldNI n I)))
  exact (continuous_pi fun _ => (continuous_blockIt n I).comp continuous_fst).prodMk continuous_const

theorem barFoldN_equiv (p : FibX n I Finset.univ × GLPlus n I) (g : (∀ t, MatrixUnits (I t)) × GLPlus n I) :
    Prod.map (foldNX n I) (fun _ => (1 : GLPlus 1 (foldNI n I))) ((rigidGL n I Finset.univ).act p g) =
      (rigidGL 1 (foldNI n I) Finset.univ).act (Prod.map (foldNX n I) (fun _ => (1 : GLPlus 1 (foldNI n I))) p)
        (foldNGrp n I g) :=
  Prod.ext (funext fun _ => Subtype.ext (smashIt_act n I (fun s => (p.1 s).1) g.1)) (Subsingleton.elim _ _)

/-- **The general fold of the actual rigid bar** `E_I^{𝐧}(𝐧) ⟶ E_{(Σ I)}(𝟏)`. -/
abbrev barFoldN : (rigidGL n I Finset.univ).actionCat.singNerve ⟶ (rigidGL 1 (foldNI n I) Finset.univ).actionCat.singNerve :=
  actMap _ _ (Prod.map (foldNX n I) (fun _ => 1)) ((continuous_foldNX n I).prodMap continuous_const) (foldNGrp n I)
    (continuous_foldNGrp n I) (barFoldN_equiv n I)

theorem baseFoldN_equiv (p : FibX n I ∅ × GLPlus n I) (g : (∀ t, MatrixUnits (I t)) × GLPlus n I) :
    Prod.map (fun _ => bpt 1 (foldNI n I) ∅) (fun _ => (1 : GLPlus 1 (foldNI n I))) ((rigidGL n I ∅).act p g) =
      (rigidGL 1 (foldNI n I) ∅).act (Prod.map (fun _ => bpt 1 (foldNI n I) ∅) (fun _ => (1 : GLPlus 1 (foldNI n I))) p)
        (foldNGrp n I g) :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- **The general fold of the bases** `B_I ⟶ B_{(Σ I)}`. -/
abbrev baseFoldN : (rigidGL n I ∅).actionCat.singNerve ⟶ (rigidGL 1 (foldNI n I) ∅).actionCat.singNerve :=
  actMap _ _ (Prod.map (fun _ => bpt 1 (foldNI n I) ∅) (fun _ => 1)) (continuous_const.prodMap continuous_const)
    (foldNGrp n I) (continuous_foldNGrp n I) (baseFoldN_equiv n I)

/-- **Zero-section square of the general fold.** -/
theorem barFoldN_zsec : zsec (I := I) Finset.univ ≫ barFoldN n I = baseFoldN n I ≫ zsec (I := foldNI n I) Finset.univ := by
  refine actBar_ext _ _ (fun m e t => Prod.ext (funext fun s => Subtype.ext ?_) (Subsingleton.elim _ _))
    (fun _ _ _ => rfl)
  change smashIt n I (fun r => (((x0 e t).1) r).1) = sphBase (rkSum n I)
  rw [show (fun r => (((x0 e t).1) r).1) = fun r => sphBase (I r) from funext fun r => fibX_empty_eq n I _ r]
  exact smashIt_base n I

/-- The fibre map of the general fold, as a map of spaces. -/
def fibFoldN : TopCat.of (FibX n I Finset.univ) ⟶ TopCat.of (FibX 1 (foldNI n I) Finset.univ) :=
  TopCat.ofHom ⟨foldNX n I, continuous_foldNX n I⟩

/-- **Fibre square of the general fold.** -/
theorem barFoldN_fib :
    (rigidUntwist n I Finset.univ).incl (y₀ n I) ≫ barFoldN n I =
      TopCat.toSSet.map (fibFoldN n I) ≫ (rigidUntwist 1 (foldNI n I) Finset.univ).incl (y₀ 1 (foldNI n I)) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
  induction k using Opposite.rec with | op k =>
  obtain ⟨k⟩ := k
  refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => ?_)
  · exact (congrArg (Prod.map (foldNX n I) (fun _ => (1 : GLPlus 1 (foldNI n I)))) (x0_incl_rigid n I _ a t)).trans
      (x0_incl_rigid 1 (foldNI n I) _ ((TopCat.toSSet.map (fibFoldN n I)).app _ a) t).symm
  · refine (labs_actMap _ _ _ _ _ _ _ _ t).trans (funext fun i => ?_)
    exact ((congrArg (foldNGrp n I) (congrFun (labs_incl_rigid n I _ a t) i)).trans (map_one _)).trans
      (congrFun (labs_incl_rigid 1 (foldNI n I) _ ((TopCat.toSSet.map (fibFoldN n I)).app _ a) t) i).symm

/-! ### The general fold on the collapse union -/

/-- **The general fold of a positively collapsed piece is the zero section.** -/
theorem incl_barFoldN_of_pos {T : Finset (Fin n)} (hT : T ⊆ Finset.univ) {w : Fin n} (hw : w ∉ T) (hIw : I w ≠ 0) :
    rigidInclGL (I := I) hT ≫ barFoldN n I =
      rigidRetrGL (I := I) T ∅ ≫ baseFoldN n I ≫ zsec (I := foldNI n I) Finset.univ := by
  refine actBar_ext _ _ (fun m e t => Prod.ext (funext fun s => Subtype.ext ?_) (Subsingleton.elim _ _))
    (fun _ _ _ => rfl)
  change smashIt n I (fun r => (((x0 e t).1) r).1) = sphBase (rkSum n I)
  exact smashIt_base_of_pos n I _ w (Nat.pos_of_ne_zero hIw) (val_eq_base_of_not_mem I hw ((x0 e t).1 w))

/-- **The general fold carries `L_𝐧` into the zero section.** -/
theorem collapseUnion_le_preimage_foldN :
    collapseUnion I Finset.univ ≤
      (SSet.Subcomplex.range (zsec (I := foldNI n I) Finset.univ)).preimage (barFoldN n I) := by
  refine sup_le ?_ (iSup_le fun T => ?_)
  · refine range_le_preimage (zsec (I := I) Finset.univ) (barFoldN n I) ?_ rfl
    rw [barFoldN_zsec]
    exact range_comp_le' _ _
  · obtain ⟨T, hT⟩ := T
    refine range_le_preimage (rigidInclGL (I := I) hT.1.1) (barFoldN n I) ?_ rfl
    obtain ⟨-, h0 | ⟨w, hw, hIw⟩⟩ := hT
    · subst h0
      change SSet.Subcomplex.range (zsec (I := I) Finset.univ ≫ barFoldN n I) ≤ _
      rw [barFoldN_zsec]
      exact range_comp_le' _ _
    · rw [incl_barFoldN_of_pos n I _ (Finset.mem_sdiff.1 hw).2 hIw, ← Category.assoc]
      exact range_comp_le' _ _

/-! ### The general fold of the strict quotient fibres -/

/-- The singular fibre map of the general fold. -/
abbrev singFoldN : Untwist.singF (FibX n I Finset.univ) ⟶ Untwist.singF (FibX 1 (foldNI n I) Finset.univ) :=
  TopCat.toSSet.map (fibFoldN n I)

theorem fibreW_le_preimage_foldN :
    fibreW I Finset.univ ≤ (fibreW (foldNI n I) Finset.univ).preimage (singFoldN n I) := by
  intro k σ hσ
  change ((rigidUntwist 1 (foldNI n I) Finset.univ).incl (y₀ 1 (foldNI n I))).app _ ((singFoldN n I).app _ σ) ∈
    (collapseUnion (foldNI n I) Finset.univ).obj k
  rw [← NatTrans.comp_app_apply, ← barFoldN_fib, NatTrans.comp_app_apply]
  exact le_collapseUnion_zsec (foldNI n I) Finset.univ k (collapseUnion_le_preimage_foldN n I k hσ)

def wFoldN : (fibreW I Finset.univ : SSet.{0}) ⟶ (fibreW (foldNI n I) Finset.univ : SSet.{0}) :=
  SSet.Subcomplex.lift ((fibreW I Finset.univ).ι ≫ singFoldN n I) (fun k _ ⟨x, hx⟩ => by
    subst hx
    exact fibreW_le_preimage_foldN n I k x.2)

theorem wFoldN_ι : wFoldN n I ≫ (fibreW (foldNI n I) Finset.univ).ι = (fibreW I Finset.univ).ι ≫ singFoldN n I :=
  SSet.Subcomplex.lift_ι _ _

theorem wFoldN_toPt0 : wFoldN n I ≫ toPt0 (foldNI n I) Finset.univ = toPt0 I Finset.univ ≫ 𝟙 _ := by
  rw [Category.comp_id]
  exact SSet.comp_const _ _

/-- **The general fold of the strict quotient fibres** `QF_I ⟶ QF_{(Σ I)}`. -/
def qfFoldN : quotFibre I Finset.univ ⟶ quotFibre (foldNI n I) Finset.univ :=
  pushout.map _ _ _ _ (singFoldN n I) (𝟙 _) (wFoldN n I) (wFoldN_ι n I).symm (wFoldN_toPt0 n I).symm

theorem inl_qfFoldN :
    pushout.inl (fibreW I Finset.univ).ι (toPt0 I Finset.univ) ≫ qfFoldN n I =
      singFoldN n I ≫ pushout.inl (fibreW (foldNI n I) Finset.univ).ι (toPt0 (foldNI n I) Finset.univ) :=
  pushout.inl_desc _ _ _

theorem inr_qfFoldN :
    pushout.inr (fibreW I Finset.univ).ι (toPt0 I Finset.univ) ≫ qfFoldN n I =
      pushout.inr (fibreW (foldNI n I) Finset.univ).ι (toPt0 (foldNI n I) Finset.univ) :=
  (pushout.inr_desc _ _ _).trans (Category.id_comp _)

/-! ### The coordinates of the general fold -/

theorem csOf_base_pos {i : ℕ} (h : 0 < i) : csOf i (sphBase i) = ∞ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rfl

theorem eq_base_of_csOf {i : ℕ} (h : 0 < i) (y : SphT i) (hy : csOf i y = ∞) : y = sphBase i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact hy

/-- The one-coordinate block. -/
def oneSigma (k : ℕ) : (Σ _ : Fin 1, Fin k) ≃ Fin k where
  toFun p := p.2
  invFun j := ⟨0, j⟩
  left_inv := by rintro ⟨s, j⟩; fin_cases s; rfl
  right_inv _ := rfl

/-- The positive-coordinate equivalence of the general fold. -/
def foldNSigma : (Σ t : PosIdx I Finset.univ, Fin (I t.1)) ≃ (Σ s : PosIdx (foldNI n I) Finset.univ, Fin (foldNI n I s.1)) :=
  ((posSigma I).trans ((sigEq n I).trans (oneSigma (rkSum n I)).symm)).trans (posSigma (foldNI n I)).symm

theorem hinf_foldN (x : FibX n I Finset.univ)
    (h : ∃ t : PosIdx I Finset.univ, sphToCS t.2.2 (x t.1).1 = ∞) :
    ∃ s : PosIdx (foldNI n I) Finset.univ, sphToCS s.2.2 (foldNX n I x s.1).1 = ∞ := by
  rcases h with ⟨⟨w, hwu, hw⟩, hx⟩
  rw [sphToCS_eq_csOf] at hx
  have hpos : 0 < rkSum n I := lt_of_lt_of_le hw (le_rkSum n I w)
  refine ⟨⟨0, Finset.mem_univ _, hpos⟩, ?_⟩
  rw [sphToCS_eq_csOf]
  change csOf (rkSum n I) (smashIt n I (fun s => (x s).1)) = ∞
  rw [smashIt_base_of_pos n I _ w hw (eq_base_of_csOf hw _ hx)]
  exact csOf_base_pos hpos

theorem hfin_foldN (x : FibX n I Finset.univ) (v : ∀ t : PosIdx I Finset.univ, Fin (I t.1) → ℂ)
    (hv : ∀ t, sphToCS t.2.2 (x t.1).1 = (v t : OnePoint _)) (s : PosIdx (foldNI n I) Finset.univ) :
    sphToCS s.2.2 (foldNX n I x s.1).1 =
      ((fun k => v ((foldNSigma n I).symm ⟨s, k⟩).1 ((foldNSigma n I).symm ⟨s, k⟩).2 : Fin (foldNI n I s.1) → ℂ) :
        OnePoint _) := by
  rw [sphToCS_eq_csOf]
  change csOf (rkSum n I) (smashIt n I (fun r => (x r).1)) = _
  rw [csOf_smashIt n I _ (coordVec I v) (csOf_eq_coordVec I x v hv)]
  refine congrArg OnePoint.some (funext fun k => ?_)
  obtain ⟨⟨t, ht, hp⟩, k'⟩ := (posSigma I).symm ((sigEq n I).symm k)
  change coordVec I v ((sigEq n I).symm k).1 ((sigEq n I).symm k).2 =
    v ((posSigma I).symm ((sigEq n I).symm k)).1 ((posSigma I).symm ((sigEq n I).symm k)).2
  have hp' : 0 < I ((sigEq n I).symm k).1 := Fin.pos ((sigEq n I).symm k).2
  simp only [coordVec, hp', ↓reduceDIte]
  rfl

/-- **The realized general fold of strict quotient fibres is a weak equivalence**, for every `n` and every grade. -/
theorem weq_real_qfFoldN : IsCubicalWeakEquivalence (SSet.toTop.map (qfFoldN n I)).hom := by
  by_cases hp : Nonempty (PosIdx I Finset.univ)
  · obtain ⟨⟨t, -, ht⟩⟩ := hp
    have : Nonempty (PosIdx I Finset.univ) := ⟨⟨t, Finset.mem_univ _, ht⟩⟩
    have : Nonempty (PosIdx (foldNI n I) Finset.univ) :=
      ⟨⟨0, Finset.mem_univ _, lt_of_lt_of_le ht (le_rkSum n I t)⟩⟩
    exact weq_real_of_sigma (foldNSigma n I) ⟨foldNX n I, continuous_foldNX n I⟩ (hinf_foldN n I) (hfin_foldN n I)
      (qfFoldN n I) (inl_qfFoldN n I) (inr_qfFoldN n I)
  · have hz := allZero_of_not_pos I Finset.univ hp
    exact weq_real_of_allZero hz (fun _ _ => rkSum_eq_zero n I fun t => hz t (Finset.mem_univ _)) (qfFoldN n I)
      (inr_qfFoldN n I)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
