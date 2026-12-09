module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.GammaMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FiberwiseEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.Localization
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.PartialFoldPositiveRank
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The clause-(3) Γ quotient map on strict quotient fibres

For a pointed map `d : 𝐦₊ → 𝐧₊`, a grade `I` and `s ∈ 𝐧` (`quotGam`):

* `fibDsS`, `singDsS`, `wDs`, **`qfDs`** (strict quotient fibres of the singleton projection on the
  block `{s}`); `dsPos`, `dsSigma`, **`weq_real_qfDs`**: its realization is a cubical weak
  equivalence;
* `fibGamRes`, **`barGamRes_fib`**, `singGamRes`, `wGam`, **`qfGam : QF_{I,T_s}(𝐦) ⟶ QF_{d(I),{s}}(𝐧)`**,
  `qfGam_qfBase`;
* **`qfGam_qfDs`**: `qfGam ≫ qfDs = qfBlkFold` (strict), and **`weq_real_qfGam`**: the realized
  fibre map of the clause-(3) quotient Γ map is a cubical weak equivalence (two out of three with
  `weq_real_qfBlkFold`).

All grades (zero ranks), all `s` (empty fibres `d⁻¹ s = ∅`) are included.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.ReducedLocalization OnePoint

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {m n : ℕ} (d : Fin m → Option (Fin n)) (I : Fin m → ℕ) (s : Fin n)

/-! ### The strict fibres of the singleton projection on `{s}` -/

/-- The target grade of `d_s`. -/
abbrev dsI : Fin 1 → ℕ := pullI (gamI d I) fun _ : Fin 1 => s

/-- The fibre map of the singleton projection on `{s}`. -/
abbrev fibDsS : TopCat.of (FibX n (gamI d I) {s}) ⟶ TopCat.of (FibX 1 (dsI d I s) Finset.univ) :=
  fibPull (I := gamI d I) (e := fun _ : Fin 1 => s) (ds_single s)

abbrev singDsS : Untwist.singF (FibX n (gamI d I) {s}) ⟶ Untwist.singF (FibX 1 (dsI d I s) Finset.univ) :=
  TopCat.toSSet.map (fibDsS d I s)

theorem fibreW_le_preimage_ds :
    fibreW (gamI d I) {s} ≤ (fibreW (dsI d I s) Finset.univ).preimage (singDsS d I s) := by
  intro j σ hσ
  change ((rigidUntwist 1 (dsI d I s) Finset.univ).incl (y₀ 1 (dsI d I s))).app _ ((singDsS d I s).app _ σ) ∈
    (collapseUnion (dsI d I s) Finset.univ).obj j
  rw [← NatTrans.comp_app_apply, ← barPull_fib, NatTrans.comp_app_apply]
  exact collapseUnion_le_preimage_ds d I s j hσ

def wDs : (fibreW (gamI d I) {s} : SSet.{0}) ⟶ (fibreW (dsI d I s) Finset.univ : SSet.{0}) :=
  SSet.Subcomplex.lift ((fibreW (gamI d I) {s}).ι ≫ singDsS d I s) (fun j _ ⟨x, hx⟩ => by
    subst hx
    exact fibreW_le_preimage_ds d I s j x.2)

theorem wDs_ι : wDs d I s ≫ (fibreW (dsI d I s) Finset.univ).ι = (fibreW (gamI d I) {s}).ι ≫ singDsS d I s :=
  SSet.Subcomplex.lift_ι _ _

theorem wDs_toPt0 : wDs d I s ≫ toPt0 (dsI d I s) Finset.univ = toPt0 (gamI d I) {s} ≫ 𝟙 _ := by
  rw [Category.comp_id]
  exact SSet.comp_const _ _

/-- **The strict quotient fibre map of the singleton projection** `QF_{d(I),{s}} ⟶ QF_{(j_s)}`. -/
def qfDs : quotFibre (gamI d I) {s} ⟶ quotFibre (dsI d I s) Finset.univ :=
  pushout.map _ _ _ _ (singDsS d I s) (𝟙 _) (wDs d I s) (wDs_ι d I s).symm (wDs_toPt0 d I s).symm

theorem inl_qfDs :
    pushout.inl (fibreW (gamI d I) {s}).ι (toPt0 (gamI d I) {s}) ≫ qfDs d I s =
      singDsS d I s ≫ pushout.inl (fibreW (dsI d I s) Finset.univ).ι (toPt0 (dsI d I s) Finset.univ) :=
  pushout.inl_desc _ _ _

theorem inr_qfDs :
    pushout.inr (fibreW (gamI d I) {s}).ι (toPt0 (gamI d I) {s}) ≫ qfDs d I s =
      pushout.inr (fibreW (dsI d I s) Finset.univ).ι (toPt0 (dsI d I s) Finset.univ) :=
  (pushout.inr_desc _ _ _).trans (Category.id_comp _)

/-- The positive indices of the singleton projection. -/
def dsPos : PosIdx (dsI d I s) Finset.univ ≃ PosIdx (gamI d I) {s} where
  toFun u := ⟨s, Finset.mem_singleton_self s, u.2.2⟩
  invFun t := ⟨0, Finset.mem_univ _, show 0 < gamI d I s from (Finset.mem_singleton.1 t.2.1) ▸ t.2.2⟩
  left_inv _ := Subtype.ext (Subsingleton.elim _ _)
  right_inv t := Subtype.ext (Finset.mem_singleton.1 t.2.1).symm

def dsSigma : (Σ t : PosIdx (gamI d I) {s}, Fin (gamI d I t.1)) ≃
    (Σ u : PosIdx (dsI d I s) Finset.univ, Fin (dsI d I s u.1)) :=
  (Equiv.sigmaCongrLeft (β := fun t : PosIdx (gamI d I) {s} => Fin (gamI d I t.1)) (dsPos d I s)).symm

theorem hinf_ds (x : FibX n (gamI d I) {s}) (h : ∃ t : PosIdx (gamI d I) {s}, sphToCS t.2.2 (x t.1).1 = ∞) :
    ∃ u : PosIdx (dsI d I s) Finset.univ,
      sphToCS u.2.2 (pullX (I := gamI d I) (e := fun _ : Fin 1 => s) (ds_single s) x u.1).1 = ∞ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(dsPos d I s).symm t, ?_⟩
  have e := (dsPos d I s).apply_symm_apply t
  generalize (dsPos d I s).symm t = u at e ⊢
  subst e
  exact ht

theorem hfin_ds (x : FibX n (gamI d I) {s}) (v : ∀ t : PosIdx (gamI d I) {s}, Fin (gamI d I t.1) → ℂ)
    (hv : ∀ t, sphToCS t.2.2 (x t.1).1 = (v t : OnePoint _)) (u : PosIdx (dsI d I s) Finset.univ) :
    sphToCS u.2.2 (pullX (I := gamI d I) (e := fun _ : Fin 1 => s) (ds_single s) x u.1).1 =
      ((fun k => v ((dsSigma d I s).symm ⟨u, k⟩).1 ((dsSigma d I s).symm ⟨u, k⟩).2 : Fin (dsI d I s u.1) → ℂ) :
        OnePoint _) :=
  hv (dsPos d I s u)

/-- **The realized strict quotient fibre map of the singleton projection is a weak equivalence.** -/
theorem weq_real_qfDs : IsCubicalWeakEquivalence (SSet.toTop.map (qfDs d I s)).hom := by
  by_cases hp : Nonempty (PosIdx (gamI d I) {s})
  · obtain ⟨t⟩ := hp
    have : Nonempty (PosIdx (gamI d I) {s}) := ⟨t⟩
    have : Nonempty (PosIdx (dsI d I s) Finset.univ) := ⟨(dsPos d I s).symm t⟩
    exact weq_real_of_sigma (dsSigma d I s)
      ⟨pullX (I := gamI d I) (e := fun _ : Fin 1 => s) (ds_single s), continuous_pullX (I := gamI d I) _⟩
      (hinf_ds d I s) (hfin_ds d I s) (qfDs d I s) (inl_qfDs d I s) (inr_qfDs d I s)
  · have hz := allZero_of_not_pos (gamI d I) {s} hp
    exact weq_real_of_allZero hz (fun _ _ => hz s (Finset.mem_singleton_self s)) (qfDs d I s) (inr_qfDs d I s)

/-! ### The strict fibres of the clause-(3) Γ map -/

/-- The fibre map of the restriction of `d^E`. -/
def fibGamRes : TopCat.of (FibX m I (gPre d s)) ⟶ TopCat.of (FibX n (gamI d I) {s}) :=
  TopCat.ofHom ⟨resX (gamX d I) (Finset.subset_univ _) (gam_hP d I s),
    continuous_resX (gamX d I) (continuous_gamX d I) _ _⟩

/-- **Fibre square of the restriction of `d^E`.** -/
theorem barGamRes_fib :
    (rigidUntwist m I (gPre d s)).incl (y₀ m I) ≫ barGamRes d I s =
      TopCat.toSSet.map (fibGamRes d I s) ≫ (rigidUntwist n (gamI d I) {s}).incl (y₀ n (gamI d I)) := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun a => ?_)
  induction j using Opposite.rec with | op j =>
  obtain ⟨j⟩ := j
  refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => ?_)
  · exact (congrArg (Prod.map (resX (gamX d I) (Finset.subset_univ _) (gam_hP d I s))
        (1 : GLPlus m I →* GLPlus n (gamI d I))) (x0_incl_rigid m I _ a t)).trans
      (x0_incl_rigid n (gamI d I) _ ((TopCat.toSSet.map (fibGamRes d I s)).app _ a) t).symm
  · refine (labs_actMap _ _ _ _ _ _ _ _ t).trans (funext fun i => ?_)
    exact ((congrArg ((gamGrp d I).prodMap 1) (congrFun (labs_incl_rigid m I _ a t) i)).trans (map_one _)).trans
      (congrFun (labs_incl_rigid n (gamI d I) _ ((TopCat.toSSet.map (fibGamRes d I s)).app _ a) t) i).symm

abbrev singGamRes : Untwist.singF (FibX m I (gPre d s)) ⟶ Untwist.singF (FibX n (gamI d I) {s}) :=
  TopCat.toSSet.map (fibGamRes d I s)

theorem fibreW_le_preimage_gam :
    fibreW I (gPre d s) ≤ (fibreW (gamI d I) {s}).preimage (singGamRes d I s) := by
  intro j σ hσ
  change ((rigidUntwist n (gamI d I) {s}).incl (y₀ n (gamI d I))).app _ ((singGamRes d I s).app _ σ) ∈
    (collapseUnion (gamI d I) {s}).obj j
  rw [← NatTrans.comp_app_apply, ← barGamRes_fib, NatTrans.comp_app_apply]
  exact le_collapseUnion_zsec (gamI d I) {s} j (collapseUnion_le_preimage_gam d I s j hσ)

def wGam : (fibreW I (gPre d s) : SSet.{0}) ⟶ (fibreW (gamI d I) {s} : SSet.{0}) :=
  SSet.Subcomplex.lift ((fibreW I (gPre d s)).ι ≫ singGamRes d I s) (fun j _ ⟨x, hx⟩ => by
    subst hx
    exact fibreW_le_preimage_gam d I s j x.2)

theorem wGam_ι : wGam d I s ≫ (fibreW (gamI d I) {s}).ι = (fibreW I (gPre d s)).ι ≫ singGamRes d I s :=
  SSet.Subcomplex.lift_ι _ _

theorem wGam_toPt0 : wGam d I s ≫ toPt0 (gamI d I) {s} = toPt0 I (gPre d s) ≫ 𝟙 _ := by
  rw [Category.comp_id]
  exact SSet.comp_const _ _

/-- **The strict quotient fibre map of the clause-(3) Γ map** `QF_{I,T_s}(𝐦) ⟶ QF_{d(I),{s}}(𝐧)`. -/
def qfGam : quotFibre I (gPre d s) ⟶ quotFibre (gamI d I) {s} :=
  pushout.map _ _ _ _ (singGamRes d I s) (𝟙 _) (wGam d I s) (wGam_ι d I s).symm (wGam_toPt0 d I s).symm

theorem inl_qfGam :
    pushout.inl (fibreW I (gPre d s)).ι (toPt0 I (gPre d s)) ≫ qfGam d I s =
      singGamRes d I s ≫ pushout.inl (fibreW (gamI d I) {s}).ι (toPt0 (gamI d I) {s}) :=
  pushout.inl_desc _ _ _

theorem inr_qfGam :
    pushout.inr (fibreW I (gPre d s)).ι (toPt0 I (gPre d s)) ≫ qfGam d I s =
      pushout.inr (fibreW (gamI d I) {s}).ι (toPt0 (gamI d I) {s}) :=
  (pushout.inr_desc _ _ _).trans (Category.id_comp _)

theorem qfGam_qfBase : (qfGam d I s).app _ (qfBase I (gPre d s)) = qfBase (gamI d I) {s} :=
  congrArg (fun φ => φ.app (op ⦋0⦌) Untwist.v0) (inr_qfGam d I s)

/-- **The strict fibre factorization**: `qfGam ≫ qfDs = qfBlkFold`. -/
theorem qfGam_qfDs : qfGam d I s ≫ qfDs d I s = qfBlkFold I (gPre d s) := by
  refine pushout.hom_ext ?_ ?_
  · rw [reassoc_of% (inl_qfGam d I s), inl_qfDs, ← Category.assoc, ← Functor.map_comp,
      reassoc_of% (inl_qfBlk I (gPre d s)), inl_qfFoldN, ← Category.assoc, ← Functor.map_comp]
    rfl
  · rw [reassoc_of% (inr_qfGam d I s), inr_qfDs, reassoc_of% (inr_qfBlk I (gPre d s)), inr_qfFoldN]

/-- **The realized fibre map of the clause-(3) quotient Γ map is a weak equivalence**, for every pointed `d`, every
`s` (empty fibre included) and every grade. -/
theorem weq_real_qfGam : IsCubicalWeakEquivalence (SSet.toTop.map (qfGam d I s)).hom := by
  have h := weq_real_qfBlkFold I (gPre d s)
  rw [← qfGam_qfDs, Functor.map_comp] at h
  exact (weq_real_qfDs d I s).of_comp h

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
