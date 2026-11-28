module

public import StableAdams.AlgebraicTopology.Localization.Spectra.ReplacementAdditive
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.ForgetPreservesColimits
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.CoefficientMap
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.FilteredColimitLifting
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.SequentialLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SequentialColimit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sequential colimits of `p`-local equivalences; `HR(ℤ_(p))` as the telescope of `Hℤ`

* **`seq_ι_WJp`**: for every sequence `X : ℕ ⥤ SymmetricSpectrum` whose transitions lie in `W_{J_p}`, the
  coprojection `X₀ ⟶ colim X` lies in `W_{J_p}` (level-monomorphic replacement `seqRep`, the central
  trivial cofibrations `llp_rlp_genJp_eq'`, Mathlib transfinite lifting, `FilteredRLP.rlp_colimMap`);
* the prime-to-`p` telescope `tT`, `NT` (`dvd_NT`), units `NU`, multiplications `muT`, legs `psiT`
  (`psiT_muT`, `psiT_injective`); **`exists_denom`**: every vector over `ℤ_(p)` has a common denominator `N_i`;
* `telD`, **`telC`**: the actual Γ-level telescope `Hℤ --μ₀--> Hℤ --μ₁--> ⋯` with legs `H(ψ_i)` into `HR(ℤ_(p))`;
  `pointedIsColimit`; **`telC_isColimit`**: `HR(ℤ_(p))` is its colimit (levelwise, `isColimitOfLevels`,
  `evaluationJointlyReflectsColimits`, Mathlib `Types.FilteredColimit.isColimitOf'`);
* **`V_coef_WJp`**: `V(coefMap (coefP p)) : V Hℤ ⟶ V HR(ℤ_(p))` is a `p`-local equivalence (`W_{J_p}`), from `V_mu_WJp`, `seq_ι_WJp` and `V` preserving the colimit.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
  StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- **A sequential colimit of `p`-local equivalences is reached by a `p`-local equivalence.** -/
theorem seq_ι_WJp (X : ℕ ⥤ SymmetricSpectrum) (hX : ∀ n, WJp p (X.map (homOfLE (Nat.le_succ n)))) :
    WJp p (colimit.ι X 0) := by
  have hTr : ∀ n, (Jp p).rlp.llp (seqTr X n) := fun n => by
    rw [llp_rlp_genJp_eq']
    refine ⟨cofData.hi _, ?_⟩
    have h1 : WJp p (seqTr X n ≫ (seqStage X (n + 1)).2) := by
      rw [seqTr_fac]
      exact (WJp p).comp_mem _ _ (levelW_le_WJp p _ (seqRepπ_levelW X n)) (hX n)
    exact (WJp p).of_postcomp _ _ (levelW_le_WJp p _ (seqRepπ_levelW X (n + 1))) h1
  have hY : (Jp p).rlp.llp (colimit.ι (seqRep X) 0) := fun _ _ q hq => by
    refine HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot
      (c := colimit.cocone (seqRep X)) (colimit.isColimit (seqRep X)) fun j _ => ?_
    have e : (seqRep X).map (homOfLE (Order.le_succ j)) = seqTr X j := by
      rw [show homOfLE (Order.le_succ j) = homOfLE (Nat.le_succ j) from rfl]
      exact Functor.ofSequence_map_homOfLE_succ _ j
    rw [e]
    exact hTr j _ hq
  have hπ : levelW (colimMap (seqRepπ X)) :=
    ((levelF_levelW_iff _).2 ((rlp_genI_iff _).1
      (StableAdams.FiniteCellSpectra.FilteredRLP.rlp_colimMap (seqRepπ X) (seqRepπ_rlp X)))).2
  have e : colimit.ι (seqRep X) 0 ≫ colimMap (seqRepπ X) = colimit.ι X 0 := by
    rw [ι_colimMap, seqRepπ_app]
    exact Category.id_comp _
  rw [← e]
  exact (WJp p).comp_mem _ _ (llp_rlp_genJp_le_cof_inf_WJp p _ hY).2 (levelW_le_WJp p _ hπ)

/-! ### The prime-to-`p` telescope integers -/

/-- The `i`-th telescope factor: `i + 1` if prime to `p`, else `1`. -/
def tT (i : ℕ) : ℕ := if Nat.Coprime (i + 1) p then i + 1 else 1

omit [Fact p.Prime] in
theorem tT_pos (i : ℕ) : 0 < tT p i := by unfold tT; split_ifs <;> omega

omit [Fact p.Prime] in
theorem tT_coprime (i : ℕ) : Nat.Coprime (tT p i) p := by
  unfold tT; split_ifs with h
  · exact h
  · exact Nat.coprime_one_left p

/-- `N_i = ∏_{k < i} t_k`. -/
def NT (i : ℕ) : ℕ := ∏ k ∈ Finset.range i, tT p k

omit [Fact p.Prime] in
theorem NT_succ (i : ℕ) : NT p (i + 1) = NT p i * tT p i := Finset.prod_range_succ _ _

omit [Fact p.Prime] in
theorem NT_coprime (i : ℕ) : Nat.Coprime (NT p i) p :=
  Nat.Coprime.prod_left fun k _ => tT_coprime p k

omit [Fact p.Prime] in
theorem dvd_NT {d : ℕ} (hd : 0 < d) (hdp : Nat.Coprime d p) {i : ℕ} (hi : d ≤ i) : d ∣ NT p i := by
  have hmem : d - 1 ∈ Finset.range i := Finset.mem_range.2 (by omega)
  have ht : tT p (d - 1) = d := by unfold tT; rw [ite_eq_left_iff.2 (fun h => absurd (by rwa [Nat.sub_add_cancel hd]) h)]; omega
  rw [← ht]
  exact Finset.dvd_prod_of_mem _ hmem

theorem isUnit_nat_coprime {d : ℕ} (hdp : Nat.Coprime d p) :
    IsUnit (((d : ℤ) : StableAdams.ArithmeticFractureSquare.PLocal.R p)) := by
  have hmem : (d : ℤ) ∈ (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl := by
    change (d : ℤ) ∉ StableAdams.ArithmeticFractureSquare.PLocal.P p
    rw [StableAdams.ArithmeticFractureSquare.PLocal.P, Ideal.mem_span_singleton]
    intro h
    have h' : p ∣ d := by exact_mod_cast h
    have := Nat.Coprime.eq_one_of_dvd hdp.symm h'
    exact (Fact.out : p.Prime).one_lt.ne' this
  have hu := IsLocalization.map_units (StableAdams.ArithmeticFractureSquare.PLocal.R p) ⟨(d : ℤ), hmem⟩
  have e : algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) d = ((d : ℤ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
    eq_intCast _ _
  rwa [e] at hu

/-- The unit `N_i ∈ ℤ_(p)ˣ`. -/
abbrev NU (i : ℕ) : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ := (isUnit_nat_coprime p (NT_coprime p i)).unit

/-- The telescope multiplication `μ_i = t_i • id : ℤ →+ ℤ`. -/
abbrev muT (i : ℕ) : ℤ →+ ℤ := tT p i • AddMonoidHom.id ℤ

/-- The telescope legs `ψ_i(x) = x / N_i`. -/
abbrev psiT (i : ℕ) : ℤ →+ StableAdams.ArithmeticFractureSquare.PLocal.R p :=
  (AddMonoidHom.mulLeft (((NU p i)⁻¹ : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ) : StableAdams.ArithmeticFractureSquare.PLocal.R p)).comp (coefP p)

theorem psiT_muT (i : ℕ) : (psiT p (i + 1)).comp (muT p i) = psiT p i := by
  ext
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
    one_smul, coefP]
  have hN : ((NU p (i + 1) : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) =
      ((NU p i : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) * ((tT p i : ℤ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
    simp [NU, NT_succ]
  rw [Units.inv_mul_eq_iff_eq_mul, hN]
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_nsmul, eq_intCast, nsmul_eq_mul]
  push_cast
  rw [mul_one, mul_one, mul_comm _ ((tT p i : StableAdams.ArithmeticFractureSquare.PLocal.R p)), mul_assoc, Units.mul_inv, mul_one]

theorem psiT_injective (i : ℕ) : Function.Injective (psiT p i) := by
  intro a b h
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft] at h
  exact coefP_injective p ((Units.mul_right_inj _).1 h)

/-- **Every vector over `ℤ_(p)` has a common denominator `N_i`.** -/
theorem exists_denom {n : ℕ} (v : Fin (n + 1) → StableAdams.ArithmeticFractureSquare.PLocal.R p) :
    ∃ i : ℕ, ∃ w : Fin (n + 1) → ℤ, ∀ x, psiT p i (w x) = v x := by
  have hrep : ∀ x, ∃ a : ℤ, ∃ s : (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl,
      IsLocalization.mk' (StableAdams.ArithmeticFractureSquare.PLocal.R p) a s = v x := fun x => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl (v x)
    exact ⟨a, s, h⟩
  choose a s hs using hrep
  have hsp : ∀ x, Nat.Coprime (s x : ℤ).natAbs p := fun x => by
    have hx := (s x).2
    change ((s x : ℤ)) ∉ StableAdams.ArithmeticFractureSquare.PLocal.P p at hx
    simp only [StableAdams.ArithmeticFractureSquare.PLocal.P, Ideal.mem_span_singleton] at hx
    refine (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 fun h => hx ?_))
    exact Int.natCast_dvd.2 h
  have hpos : ∀ x, 0 < (s x : ℤ).natAbs := fun x => by
    have hx := (s x).2
    change ((s x : ℤ)) ∉ StableAdams.ArithmeticFractureSquare.PLocal.P p at hx
    refine Int.natAbs_pos.2 fun h0 => hx ?_
    rw [h0]; exact Ideal.zero_mem _
  let i := ∏ x, (s x : ℤ).natAbs
  have hle : ∀ x, (s x : ℤ).natAbs ≤ i := fun x =>
    Nat.le_of_dvd (Finset.prod_pos fun y _ => hpos y) (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))
  have hdvd : ∀ x, (s x : ℤ) ∣ (NT p i : ℤ) := fun x =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_NT p (hpos x) (hsp x) (hle x)))
  choose c hc using hdvd
  refine ⟨i, fun x => a x * c x, fun x => ?_⟩
  rw [← hs x]
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, coefP, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, eq_intCast]
  rw [Units.inv_mul_eq_iff_eq_mul]
  have hNU : ((NU p i : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) =
      ((s x : ℤ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) * ((c x : ℤ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
    simp only [NU, IsUnit.unit_spec]
    rw [show ((NT p i : ℕ) : ℤ) = (s x : ℤ) * c x from hc x]
    push_cast; ring
  rw [hNU]
  have hm := IsLocalization.mk'_spec (StableAdams.ArithmeticFractureSquare.PLocal.R p) (a x) (s x)
  rw [eq_intCast, eq_intCast] at hm
  push_cast
  calc ((a x : ℤ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) * (c x : StableAdams.ArithmeticFractureSquare.PLocal.R p) =
      (IsLocalization.mk' (StableAdams.ArithmeticFractureSquare.PLocal.R p) (a x) (s x) * ((s x : ℤ) : StableAdams.ArithmeticFractureSquare.PLocal.R p)) *
        (c x : StableAdams.ArithmeticFractureSquare.PLocal.R p) := by rw [hm]
    _ = _ := by ring

/-! ### The telescope cocone -/

/-- The telescope diagram `Hℤ --μ₀--> Hℤ --μ₁--> ⋯`. -/
abbrev telD : ℕ ⥤ Spectrum.{0} := Functor.ofSequence (fun i => Hm (muT p i))

/-- **The telescope cocone** with tip `HR(ℤ_(p))` and legs `H(ψ_i)`. -/
def telC : Cocone (telD p) where
  pt := (gammaSpace (StableAdams.ArithmeticFractureSquare.PLocal.R p)).nabla
  ι := NatTrans.ofSequence (fun i => Hm (psiT p i)) (fun i => by
    erw [Functor.ofSequence_map_homOfLE_succ, Hm_comp, psiT_muT, Category.comp_id])

/-- The forgetful functor of pointed types. -/
def ptForget : Pointed.{0} ⥤ Type where
  obj X := X.X
  map f := ↾f.toFun

/-- A pointed cocone over a nonempty index whose underlying types form a colimit is a colimit. -/
def pointedIsColimit {J : Type} [Category J] [Nonempty J] {F : J ⥤ Pointed.{0}} (c : Cocone F)
    (h : IsColimit (ptForget.mapCocone c)) : IsColimit c where
  desc s := ⟨h.desc (ptForget.mapCocone s), by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    have hf := ConcreteCategory.congr_hom (h.fac (ptForget.mapCocone s) j) (F.obj j).point
    change (h.desc (ptForget.mapCocone s)) ((c.ι.app j).toFun (F.obj j).point) = (s.ι.app j).toFun _ at hf
    rw [(c.ι.app j).map_point, (s.ι.app j).map_point] at hf
    exact hf⟩
  fac s j := Pointed.Hom.ext (funext fun x => ConcreteCategory.congr_hom (h.fac (ptForget.mapCocone s) j) x)
  uniq s m hm := Pointed.Hom.ext (funext fun x => ConcreteCategory.congr_hom
    (h.uniq (ptForget.mapCocone s) (ptForget.map m) (fun j =>
      (ptForget.map_comp _ _).symm.trans (congrArg ptForget.map (hm j)))) x)

/-- **`HR(ℤ_(p))` is the actual sequential colimit of the telescope of `Hℤ`.** -/
def telC_isColimit : IsColimit (telC p) :=
  StableAdams.ConnectiveComplexKTheory.SymStab.SeqFilt.isColimitOfLevels (telC p) fun k =>
    evaluationJointlyReflectsColimits _ fun K => pointedIsColimit _ <|
      Types.FilteredColimit.isColimitOf' _ _
        (fun v => by
          obtain ⟨i, w, hw⟩ := exists_denom p v.1
          refine ⟨i, ⟨fun y => if y = 0 then 0 else w y, by simp⟩, ?_⟩
          refine Subtype.ext (funext fun y => ?_)
          change v.1 y = psiT p i (if y = 0 then 0 else w y)
          by_cases hy : y = 0
          · subst hy; rw [ite_eq_left_iff.2 (fun h => absurd rfl h), map_zero]; exact v.2
          · rw [ite_eq_right_iff.2 (fun h => absurd h hy)]; exact (hw y).symm)
        (fun i x y hxy => by
          refine ⟨i, 𝟙 i, ?_⟩
          have hxy' : x = y := Subtype.ext (funext fun z => psiT_injective p i
            (congrFun (congrArg Subtype.val hxy) z))
          rw [hxy'])

theorem psiT_zero : psiT p 0 = coefP p := by
  ext
  simp [psiT, NU, NT]

/-- **The coefficient map `V Hℤ ⟶ V HR(ℤ_(p))` is a `p`-local equivalence.** -/
theorem V_coef_WJp : WJp p (forgetSeqLeft.map (coefMap (coefP p))) := by
  haveI := forgetSeqAdj.leftAdjoint_preservesColimits
  have hX : ∀ n, WJp p ((telD p ⋙ forgetSeqLeft).map (homOfLE (Nat.le_succ n))) := fun n => by
    rw [Functor.comp_map]
    erw [Functor.ofSequence_map_homOfLE_succ]
    exact V_mu_WJp p (tT p n) (tT_pos p n) (tT_coprime p n)
  have h0 := seq_ι_WJp p (telD p ⋙ forgetSeqLeft) hX
  have hV : IsColimit (forgetSeqLeft.mapCocone (telC p)) := isColimitOfPreserves forgetSeqLeft (telC_isColimit p)
  have e : colimit.ι (telD p ⋙ forgetSeqLeft) 0 ≫ (colimit.isoColimitCocone ⟨_, hV⟩).hom =
      forgetSeqLeft.map ((telC p).ι.app 0) := colimit.isoColimitCocone_ι_hom _ _
  have he : (telC p).ι.app 0 = coefMap (coefP p) := by
    change Hm (psiT p 0) = _
    rw [psiT_zero]
  rw [he] at e
  have h := (WJp p).comp_mem _ _ h0 (levelW_le_WJp p _ (StableAdams.SectionedFibrationClassification.SymStab.levelW_iso
    (colimit.isoColimitCocone ⟨_, hV⟩)))
  rw [e] at h
  exact h

end StableAdams.AlgebraicPermutativeCategories.RankLocal
