module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.TrivialOverSimplices
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FiberSmash
public import Mathlib.Tactic.Basify
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FoldAssociativity
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.PartialFoldPositiveRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.PartialFoldAllRanks
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockRetraction
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.Localization
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate pullbacks and the block restriction of the actual rigid bars

For a map of coordinate sets `e : Fin k → Fin m`, a grade `I : Fin m → ℕ` and blocks `S ⊆ 𝐦`, `S' ⊆ 𝐤` with
`e u ∈ S → u ∈ S'`:

* `pullI I e = I ∘ e`, `pullX`, `pullGrp`, **`barPull : E_I^S(𝐦) ⟶ E_{I∘e}^{S'}(𝐤)`**: the actual coordinate
  pullback `x ↦ x ∘ e` of fibre points, with the factorwise labels `g ↦ g ∘ e` (the free `GL^+` factor goes to `1`);
  `basePull` on the bases;
* strict squares: **`barPull_incl`** (rigid inclusions), **`barPull_zsec`** (zero sections),
  **`barPull_fib`** (constant-label fibre inclusions);

For a block `A ⊆ 𝐦`, ordered as `blkE A : Fin |A| ↪ Fin m` (`Finset.orderEmbOfFin`), and `blkI I A = I ∘ blkE A`:

* **`collapseUnion_le_preimage_blk`**: the block restriction carries the corrected collapse union `L_A` of `E_I^A(𝐦)`
  into the corrected collapse union of `E_{blkI}^{𝐤}(𝐤)` (piece `T ↦ blkE⁻¹ T`; the zero-rank and `T = ∅` cases kept);
* `wBlk`, **`qfBlk : QF_{I,A} ⟶ QF_{blkI,𝐤}`**: the block restriction of the strict collapse fibres
  and of the strict quotient fibres;
* `blkPos`, `blkSigma`, **`weq_real_qfBlk`**: the realized strict quotient fibre restriction is a cubical weak
  equivalence for every block (empty and all-zero blocks included).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero OnePoint

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### Coordinate pullbacks -/

section Pull

variable {m k : ℕ} (I : Fin m → ℕ) (e : Fin k → Fin m)

/-- The pulled-back grade `I ∘ e`. -/
abbrev pullI : Fin k → ℕ := fun u => I (e u)

variable {I e}

/-- **The coordinate pullback of fibre points** `x ↦ x ∘ e`. -/
def pullX {S : Finset (Fin m)} {S' : Finset (Fin k)} (hS : ∀ u, e u ∈ S → u ∈ S') (x : FibX m I S) :
    FibX k (pullI I e) S' :=
  fun u => ⟨(x (e u)).1, mem_sphSet_of_notMem fun hu => val_eq_base_of_not_mem I (fun h => hu (hS u h)) (x (e u))⟩

theorem continuous_pullX {S : Finset (Fin m)} {S' : Finset (Fin k)} (hS : ∀ u, e u ∈ S → u ∈ S') :
    Continuous (pullX (I := I) hS) :=
  continuous_pi fun u => ((continuous_apply (e u)).subtype_val).subtype_mk _

variable (I e) in
/-- The group map of the pullback: `g ↦ g ∘ e`, and `1` on the free factor. -/
def pullGrp : (∀ t, MatrixUnits (I t)) × GLPlus m I →* (∀ u, MatrixUnits (pullI I e u)) × GLPlus k (pullI I e) :=
  (MonoidHom.pi fun u => Pi.evalMonoidHom (fun t => MatrixUnits (I t)) (e u)).prodMap 1

theorem continuous_pullGrp : Continuous (pullGrp I e) := by
  change Continuous fun g : (∀ t, MatrixUnits (I t)) × GLPlus m I =>
    ((fun u => g.1 (e u)), (1 : GLPlus k (pullI I e)))
  exact (continuous_pi fun u => (continuous_apply (e u)).comp continuous_fst).prodMk continuous_const

theorem pull_equiv {S : Finset (Fin m)} {S' : Finset (Fin k)} (hS : ∀ u, e u ∈ S → u ∈ S')
    (p : FibX m I S × GLPlus m I) (g : (∀ t, MatrixUnits (I t)) × GLPlus m I) :
    Prod.map (pullX hS) (fun _ => (1 : GLPlus k (pullI I e))) ((rigidGL m I S).act p g) =
      (rigidGL k (pullI I e) S').act (Prod.map (pullX hS) (fun _ => (1 : GLPlus k (pullI I e))) p)
        (pullGrp I e g) :=
  Prod.ext (funext fun _ => Subtype.ext rfl) (mul_one (1 : GLPlus k (pullI I e))).symm

/-- **The coordinate pullback of the actual rigid bars** `E_I^S(𝐦) ⟶ E_{I∘e}^{S'}(𝐤)`. -/
abbrev barPull {S : Finset (Fin m)} {S' : Finset (Fin k)} (hS : ∀ u, e u ∈ S → u ∈ S') :
    (rigidGL m I S).actionCat.singNerve ⟶ (rigidGL k (pullI I e) S').actionCat.singNerve :=
  actMap _ _ (Prod.map (pullX hS) (fun _ => 1)) ((continuous_pullX (I := I) hS).prodMap continuous_const) (pullGrp I e)
    continuous_pullGrp (pull_equiv hS)

theorem empty_pull : ∀ u, e u ∈ (∅ : Finset (Fin m)) → u ∈ (∅ : Finset (Fin k)) := fun _ h => by simp at h

variable (I e) in
/-- **The coordinate pullback of the bases** `B_I(𝐦) ⟶ B_{I∘e}(𝐤)`. -/
abbrev basePull : (rigidGL m I ∅).actionCat.singNerve ⟶ (rigidGL k (pullI I e) ∅).actionCat.singNerve :=
  barPull (I := I) (e := e) empty_pull

/-- **Inclusion square of the pullback.** -/
theorem barPull_incl {T S : Finset (Fin m)} {T' S' : Finset (Fin k)} (hTS : T ⊆ S) (hT'S' : T' ⊆ S')
    (hT : ∀ u, e u ∈ T → u ∈ T') (hS : ∀ u, e u ∈ S → u ∈ S') :
    rigidInclGL (I := I) hTS ≫ barPull hS = barPull hT ≫ rigidInclGL (I := pullI I e) hT'S' :=
  actBar_ext _ _ (fun _ _ _ => Prod.ext (funext fun _ => Subtype.ext rfl) rfl) (fun _ _ _ => rfl)

/-- **Zero-section square of the pullback.** -/
theorem barPull_zsec {S : Finset (Fin m)} {S' : Finset (Fin k)} (hS : ∀ u, e u ∈ S → u ∈ S') :
    zsec (I := I) S ≫ barPull hS = basePull I e ≫ zsec (I := pullI I e) S' :=
  barPull_incl _ _ _ _

/-- The fibre map of the pullback, as a map of spaces. -/
def fibPull {S : Finset (Fin m)} {S' : Finset (Fin k)} (hS : ∀ u, e u ∈ S → u ∈ S') :
    TopCat.of (FibX m I S) ⟶ TopCat.of (FibX k (pullI I e) S') :=
  TopCat.ofHom ⟨pullX hS, continuous_pullX (I := I) hS⟩

/-- **Fibre square of the pullback.** -/
theorem barPull_fib {S : Finset (Fin m)} {S' : Finset (Fin k)} (hS : ∀ u, e u ∈ S → u ∈ S') :
    (rigidUntwist m I S).incl (y₀ m I) ≫ barPull hS =
      TopCat.toSSet.map (fibPull hS) ≫ (rigidUntwist k (pullI I e) S').incl (y₀ k (pullI I e)) := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun a => ?_)
  induction j using Opposite.rec with | op j =>
  obtain ⟨j⟩ := j
  refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => ?_)
  · exact (congrArg (Prod.map (pullX hS) (fun _ => (1 : GLPlus k (pullI I e)))) (x0_incl_rigid m I S a t)).trans
      (x0_incl_rigid k (pullI I e) S' ((TopCat.toSSet.map (fibPull hS)).app _ a) t).symm
  · refine (labs_actMap _ _ _ _ _ _ _ _ t).trans (funext fun i => ?_)
    exact ((congrArg (pullGrp I e) (congrFun (labs_incl_rigid m I S a t) i)).trans (map_one _)).trans
      (congrFun (labs_incl_rigid k (pullI I e) S' ((TopCat.toSSet.map (fibPull hS)).app _ a) t) i).symm

end Pull

/-! ### The ordered block -/

section Block

variable {m : ℕ} (I : Fin m → ℕ) (A : Finset (Fin m))

/-- The increasing enumeration of a block. -/
abbrev blkE : Fin A.card → Fin m := A.orderEmbOfFin rfl

/-- The block grade `I ∘ blkE A`. -/
abbrev blkI : Fin A.card → ℕ := pullI I (blkE A)

theorem blkE_mem (u : Fin A.card) : blkE A u ∈ A := Finset.orderEmbOfFin_mem A rfl u

theorem blkE_injective : Function.Injective (blkE A) := (A.orderEmbOfFin rfl).injective

theorem exists_blkE {a : Fin m} (ha : a ∈ A) : ∃ u, blkE A u = a := by
  have h : a ∈ Set.range (blkE A) := by
    rw [Finset.range_orderEmbOfFin]
    exact ha
  exact h

theorem blkE_symm (a : Fin m) (ha : a ∈ A) : blkE A ((A.orderIsoOfFin rfl).symm ⟨a, ha⟩) = a := by
  change (A.orderEmbOfFin rfl) ((A.orderIsoOfFin rfl).symm ⟨a, ha⟩) = a
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem blk_univ : ∀ u, blkE A u ∈ A → u ∈ (Finset.univ : Finset (Fin A.card)) := fun u _ => Finset.mem_univ u

/-- **The block restriction** `E_I^A(𝐦) ⟶ E_{blkI}^{𝐤}(𝐤)`. -/
abbrev barBlk : (rigidGL m I A).actionCat.singNerve ⟶ (rigidGL A.card (blkI I A) Finset.univ).actionCat.singNerve :=
  barPull (I := I) (e := blkE A) (blk_univ A)

/-- The base restriction. -/
abbrev baseBlk : (rigidGL m I ∅).actionCat.singNerve ⟶ (rigidGL A.card (blkI I A) ∅).actionCat.singNerve :=
  basePull I (blkE A)

/-- The pulled-back piece `blkE⁻¹ T`. -/
def pieceBlk (T : Finset (Fin m)) : Finset (Fin A.card) := Finset.univ.filter fun u => blkE A u ∈ T

theorem mem_pieceBlk {T : Finset (Fin m)} (u : Fin A.card) : u ∈ pieceBlk A T ↔ blkE A u ∈ T := by
  simp [pieceBlk]

/-- **The pulled-back piece of a corrected collapse piece is a corrected collapse piece.** -/
theorem pieceBlk_mem {T : Finset (Fin m)} (hT : T ∈ rigidCollapse I A) :
    pieceBlk A T ∈ rigidCollapse (blkI I A) Finset.univ := by
  obtain ⟨hTA, hc⟩ := hT
  obtain ⟨a, haA, haT⟩ := Finset.exists_of_ssubset hTA
  obtain ⟨u, rfl⟩ := exists_blkE A haA
  refine ⟨Finset.ssubset_univ_iff.2 fun h => haT ((mem_pieceBlk A u).1 (h ▸ Finset.mem_univ u)), ?_⟩
  rcases hc with h0 | ⟨w, hw, hIw⟩
  · subst h0
    left
    ext v
    simp [mem_pieceBlk]
  · right
    obtain ⟨hwA, hwT⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨v, rfl⟩ := exists_blkE A hwA
    exact ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun h => hwT ((mem_pieceBlk A v).1 h)⟩, hIw⟩

/-- **The block restriction carries `L_A` into the collapse union of the block.** -/
theorem collapseUnion_le_preimage_blk :
    collapseUnion I A ≤ (collapseUnion (blkI I A) Finset.univ).preimage (barBlk I A) := by
  refine sup_le ?_ (iSup_le fun T => ?_)
  · refine range_le_preimage (zsec (I := I) A) (barBlk I A) ?_ rfl
    refine (le_of_eq (congrArg SSet.Subcomplex.range (barPull_zsec (I := I) (e := blkE A) (blk_univ A)))).trans ?_
    exact (range_comp_le' _ _).trans (le_collapseUnion_zsec _ _)
  · obtain ⟨T, hT⟩ := T
    refine range_le_preimage (rigidInclGL (I := I) hT.1.1) (barBlk I A) ?_ rfl
    refine (le_of_eq (congrArg SSet.Subcomplex.range (barPull_incl (I := I) (e := blkE A) hT.1.1
      (Finset.subset_univ (pieceBlk A T)) (fun u h => (mem_pieceBlk A u).2 h) (blk_univ A)))).trans ?_
    exact (range_comp_le' _ _).trans (le_collapseUnion _ _ (pieceBlk_mem I A hT))

/-! ### The strict quotient fibres -/

/-- The singular fibre map of the block restriction. -/
abbrev singBlk : Untwist.singF (FibX m I A) ⟶ Untwist.singF (FibX A.card (blkI I A) Finset.univ) :=
  TopCat.toSSet.map (fibPull (I := I) (e := blkE A) (blk_univ A))

theorem fibreW_le_preimage_blk :
    fibreW I A ≤ (fibreW (blkI I A) Finset.univ).preimage (singBlk I A) := by
  intro j σ hσ
  change ((rigidUntwist A.card (blkI I A) Finset.univ).incl (y₀ A.card (blkI I A))).app _ ((singBlk I A).app _ σ) ∈
    (collapseUnion (blkI I A) Finset.univ).obj j
  rw [← NatTrans.comp_app_apply, ← barPull_fib, NatTrans.comp_app_apply]
  exact collapseUnion_le_preimage_blk I A j hσ

def wBlk : (fibreW I A : SSet.{0}) ⟶ (fibreW (blkI I A) Finset.univ : SSet.{0}) :=
  SSet.Subcomplex.lift ((fibreW I A).ι ≫ singBlk I A) (fun j _ ⟨x, hx⟩ => by
    subst hx
    exact fibreW_le_preimage_blk I A j x.2)

theorem wBlk_ι : wBlk I A ≫ (fibreW (blkI I A) Finset.univ).ι = (fibreW I A).ι ≫ singBlk I A :=
  SSet.Subcomplex.lift_ι _ _

theorem wBlk_toPt0 : wBlk I A ≫ toPt0 (blkI I A) Finset.univ = toPt0 I A ≫ 𝟙 _ := by
  rw [Category.comp_id]
  exact SSet.comp_const _ _

/-- **The block restriction of the strict quotient fibres** `QF_{I,A} ⟶ QF_{blkI,𝐤}`. -/
def qfBlk : quotFibre I A ⟶ quotFibre (blkI I A) Finset.univ :=
  pushout.map _ _ _ _ (singBlk I A) (𝟙 _) (wBlk I A) (wBlk_ι I A).symm (wBlk_toPt0 I A).symm

theorem inl_qfBlk :
    pushout.inl (fibreW I A).ι (toPt0 I A) ≫ qfBlk I A =
      singBlk I A ≫ pushout.inl (fibreW (blkI I A) Finset.univ).ι (toPt0 (blkI I A) Finset.univ) :=
  pushout.inl_desc _ _ _

theorem inr_qfBlk :
    pushout.inr (fibreW I A).ι (toPt0 I A) ≫ qfBlk I A =
      pushout.inr (fibreW (blkI I A) Finset.univ).ι (toPt0 (blkI I A) Finset.univ) :=
  (pushout.inr_desc _ _ _).trans (Category.id_comp _)

/-! ### The fibre restriction is a weak equivalence -/

/-- The positive indices of the block grade are the positive indices of the block. -/
def blkPos : PosIdx (blkI I A) Finset.univ ≃ PosIdx I A where
  toFun u := ⟨blkE A u.1, blkE_mem A u.1, u.2.2⟩
  invFun t := ⟨(A.orderIsoOfFin rfl).symm ⟨t.1, t.2.1⟩, Finset.mem_univ _,
    show 0 < I (blkE A _) by rw [blkE_symm]; exact t.2.2⟩
  left_inv u := Subtype.ext (blkE_injective A (blkE_symm A _ _))
  right_inv t := Subtype.ext (blkE_symm A _ _)

/-- The positive-coordinate equivalence of the block restriction. -/
def blkSigma : (Σ t : PosIdx I A, Fin (I t.1)) ≃ (Σ u : PosIdx (blkI I A) Finset.univ, Fin (blkI I A u.1)) :=
  (Equiv.sigmaCongrLeft (β := fun t : PosIdx I A => Fin (I t.1)) (blkPos I A)).symm

theorem hinf_blk (x : FibX m I A) (h : ∃ t : PosIdx I A, sphToCS t.2.2 (x t.1).1 = ∞) :
    ∃ s : PosIdx (blkI I A) Finset.univ, sphToCS s.2.2 (pullX (I := I) (e := blkE A) (blk_univ A) x s.1).1 = ∞ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(blkPos I A).symm t, ?_⟩
  have e := (blkPos I A).apply_symm_apply t
  generalize (blkPos I A).symm t = s at e ⊢
  subst e
  exact ht

theorem hfin_blk (x : FibX m I A) (v : ∀ t : PosIdx I A, Fin (I t.1) → ℂ)
    (hv : ∀ t, sphToCS t.2.2 (x t.1).1 = (v t : OnePoint _)) (s : PosIdx (blkI I A) Finset.univ) :
    sphToCS s.2.2 (pullX (I := I) (e := blkE A) (blk_univ A) x s.1).1 =
      ((fun k => v ((blkSigma I A).symm ⟨s, k⟩).1 ((blkSigma I A).symm ⟨s, k⟩).2 : Fin (blkI I A s.1) → ℂ) :
        OnePoint _) :=
  hv (blkPos I A s)

/-- **The realized block restriction of strict quotient fibres is a weak equivalence**, for every block. -/
theorem weq_real_qfBlk : IsCubicalWeakEquivalence (SSet.toTop.map (qfBlk I A)).hom := by
  by_cases hp : Nonempty (PosIdx I A)
  · obtain ⟨t⟩ := hp
    have : Nonempty (PosIdx I A) := ⟨t⟩
    have : Nonempty (PosIdx (blkI I A) Finset.univ) := ⟨(blkPos I A).symm t⟩
    exact weq_real_of_sigma (blkSigma I A) ⟨pullX (I := I) (e := blkE A) (blk_univ A), continuous_pullX (I := I) _⟩
      (hinf_blk I A) (hfin_blk I A) (qfBlk I A) (inl_qfBlk I A) (inr_qfBlk I A)
  · have hz := allZero_of_not_pos I A hp
    exact weq_real_of_allZero hz (fun u _ => hz _ (blkE_mem A u)) (qfBlk I A) (inr_qfBlk I A)

end Block

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
