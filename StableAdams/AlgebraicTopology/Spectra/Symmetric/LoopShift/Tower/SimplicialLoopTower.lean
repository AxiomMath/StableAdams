module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.CounitLoop
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.UniversePolymorphic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesFiniteLimits
import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.PathCone.PointedKanCospanFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.SimplicialSet.FilteredColimit.WeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.HomotopyInvariance
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The inner simplicial-loop tower of a sequential spectrum and `Q`

For a retained sequential spectrum `E` (`StableAdams.GammaSpaceHomotopyTheory.Spectrum`) put
`T_{n,i} = Ωₛⁱ E_{n+i}` with the inner-first iteration `Ωₛ⁰ K = K`, `Ωₛⁱ⁺¹ K = Ωₛⁱ (Ωₛ K)` (`inLoop`)
and transitions `Ωₛⁱ (curry σ_{n+i})` (`inTower`). Then:

* `chi i K : Ωₛⁱ K ⟶ Sing Ωⁱ |K|`, `chi 0 = η`, `chi (i+1) K = chi i (Ωₛ K) ≫ Sing Ωⁱ (e_K)` with the
  realized Kan loop evaluation `e_K` (`OmegaSpectrumReplacement.ev`), natural in `K` (`chi_natural`);
* **`alpha_eq`**: the realized adjoint `α_j` of `Q` is `e ∘ |curry σ_j|` (from
  `unit_square`, `uK_loop_ev`, `ptTop_ext_of_adj`, `nu` an isomorphism);
* `chi_trans`: `chi` commutes with the transitions of the two towers, giving the map of towers
  `chiNat E n : inTower E n ⟶ E.qDiagram n`;
* `chi_weak`: every `chi i K` is a Kan–Quillen weak equivalence for Kan `K`;
* **`colimMap_chiNat_weak`**: for `E` with Kan levels, `colim_i Ωₛⁱ E_{n+i} ⟶ (Q E)_n` is a weak
  equivalence (`isWeakEquivalence_colimMap_filtered`);
* **`inTower_colimit_contractible`**: if moreover every `π_q^{seq} E` vanishes, each
  `colim_i Ωₛⁱ E_{n+i}` is weakly contractible (`Q`-detection applied to `E ⟶ 0`,
  `isStableWeakEquivalence_toZero_iff`, and `Q 0` terminal).
-/

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Qs

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
open StableAdams.GammaSpaceHomotopyTheory.LoopComparison

noncomputable section

/-- Inner-first iterated simplicial loops. -/
def inLoop (i : ℕ) : PtSSet.{0} → PtSSet.{0} :=
  Nat.rec (motive := fun _ => PtSSet.{0} → PtSSet.{0}) (fun K => K)
    (fun _ F K => F (PtSSet.loop K)) i

/-- Inner-first iterated simplicial loops on maps. -/
def inLoopRec (i : ℕ) : ∀ (K L : PtSSet.{0}), (K ⟶ L) → (inLoop i K ⟶ inLoop i L) :=
  Nat.rec (motive := fun i => ∀ (K L : PtSSet.{0}), (K ⟶ L) → (inLoop i K ⟶ inLoop i L))
    (fun _ _ f => f) (fun _ F K L f => F _ _ (PtSSet.mapObjMap (A := ptCircle) f)) i

/-- Inner-first iterated simplicial loops on maps. -/
def inLoopMap (i : ℕ) {K L : PtSSet.{0}} (f : K ⟶ L) : inLoop i K ⟶ inLoop i L := inLoopRec i K L f

lemma singMap_comp' {A B C : PtTop.{0}} (g : A ⟶ B) (h : B ⟶ C) :
    singMap g ≫ singMap h = singMap (g ≫ h) := rfl

/-- `chi i K : Ωₛⁱ K ⟶ Sing Ωⁱ |K|`. -/
def chi (i : ℕ) : ∀ (K : PtSSet.{0}), inLoop i K ⟶ sing ((iterLoopFunctor i).obj (rp K)) :=
  Nat.rec (motive := fun i => ∀ (K : PtSSet.{0}), inLoop i K ⟶ sing ((iterLoopFunctor i).obj (rp K)))
    (fun K => uK K) (fun i F K => F (PtSSet.loop K) ≫ singMap ((iterLoopFunctor i).map (ev K))) i

theorem chi_natural (i : ℕ) : ∀ {K L : PtSSet.{0}} (f : K ⟶ L),
    inLoopMap i f ≫ chi i L = chi i K ≫ singMap ((iterLoopFunctor i).map (rmap f)) := by
  induction i with
  | zero => intro K L f; exact uK_naturality f
  | succ i ih =>
    intro K L f
    change inLoopMap i (PtSSet.mapObjMap (A := ptCircle) f) ≫ chi i (PtSSet.loop L) ≫
        singMap ((iterLoopFunctor i).map (ev L)) =
      (chi i (PtSSet.loop K) ≫ singMap ((iterLoopFunctor i).map (ev K))) ≫
        singMap ((iterLoopFunctor i).map (PtTop.loopMap (rmap f)))
    rw [← Category.assoc, ih, Category.assoc, Category.assoc, singMap_comp', singMap_comp',
      ← Functor.map_comp, ← Functor.map_comp, ev_natural]

/-- **The realized adjoint is `e ∘ |curry σ|`.** -/
theorem alpha_eq (E : Spectrum.{0}) (j : ℕ) :
    E.alphaHom j = rmap (curryEquiv (E.σ j)) ≫ ev (E.E (j + 1)) := by
  apply ptTop_ext_of_adj
  have h1 := E.unit_square j
  have h2 := uK_loop_ev (E.E (j + 1))
  have hb : E.bLoop (j + 1) 0 = nu (rp (E.E (j + 1))) := by
    unfold bLoop
    exact Category.id_comp _
  apply (cancel_mono (nu (rp (E.E (j + 1))))).1
  have L : uK (E.E j) ≫ singMap (E.alphaHom j) ≫ nu (rp (E.E (j + 1))) =
      curryEquiv (E.σ j) ≫ PtSSet.mapObjMap (A := ptCircle) (uK (E.E (j + 1))) := by
    have h := h1.symm
    rw [hb] at h
    exact h
  have R : uK (E.E j) ≫ singMap (rmap (curryEquiv (E.σ j)) ≫ ev (E.E (j + 1))) ≫
      nu (rp (E.E (j + 1))) =
      curryEquiv (E.σ j) ≫ PtSSet.mapObjMap (A := ptCircle) (uK (E.E (j + 1))) := by
    rw [← h2, ← singMap_comp']
    simp only [Category.assoc]
    rw [← Category.assoc (uK (E.E j)), ← uK_naturality, Category.assoc]
  exact (Category.assoc _ _ _).trans (L.trans (R.symm.trans (Category.assoc _ _ _).symm))

/-- `chi` commutes with the tower transitions. -/
theorem chi_trans (E : Spectrum.{0}) (j i : ℕ) :
    inLoopMap i (curryEquiv (E.σ j)) ≫ chi (i + 1) (E.E (j + 1)) = chi i (E.E j) ≫ E.bTrans j i := by
  change inLoopMap i (curryEquiv (E.σ j)) ≫ chi i (PtSSet.loop (E.E (j + 1))) ≫
      singMap ((iterLoopFunctor i).map (ev (E.E (j + 1)))) = _
  rw [← Category.assoc, chi_natural, Category.assoc, singMap_comp', ← Functor.map_comp,
    ← alpha_eq]
  rfl

/-- The inner simplicial-loop tower `i ↦ Ωₛⁱ E_{n+i}`. -/
def inTower (E : Spectrum.{0}) (n : ℕ) : ℕ ⥤ PtSSet.{0} :=
  Functor.ofSequence (X := fun i => inLoop i (E.E (n + i)))
    (fun i => inLoopMap i (curryEquiv (E.σ (n + i))))

/-- The map of towers `chi : Ωₛⁱ E_{n+i} ⟶ Sing Ωⁱ |E_{n+i}|`. -/
def chiNat (E : Spectrum.{0}) (n : ℕ) : inTower E n ⟶ E.qDiagram n :=
  NatTrans.ofSequence (fun i => chi i (E.E (n + i))) (fun i => by
    erw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact chi_trans E (n + i) i)

/-! ### Weakness -/

theorem kan_iterLoop (i : ℕ) (A : PtSSet.{0}) [SSet.KanComplex (toSSet.obj A)] :
    SSet.KanComplex (toSSet.obj (PtSSet.iterLoop i A)) := by
  induction i with
  | zero => exact inferInstanceAs (SSet.KanComplex (toSSet.obj A))
  | succ i ih => exact PuncturedCellRetraction.kanComplex_mapObj ptCircle (PtSSet.iterLoop i A)

theorem iterLoopMap_weak (i : ℕ) {A B : PtSSet.{0}} [SSet.KanComplex (toSSet.obj A)]
    [SSet.KanComplex (toSSet.obj B)] (f : A ⟶ B) (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    SSetW.IsWeakEquivalence (toSSet.map (TwoSidedNerveBarComparison.iterLoopMap f i)) := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    have := kan_iterLoop i A
    have := kan_iterLoop i B
    exact PuncturedCellRetraction.isWeakEquivalence_mapObjMap ptCircle (TwoSidedNerveBarComparison.iterLoopMap f i) ih

theorem singMap_iter_weak (i : ℕ) {W W' : PtTop.{0}} (g : W ⟶ W')
    (hg : IsWeakHomotopyEquivalence g.f) :
    SSetW.IsWeakEquivalence (toSSet.map (singMap ((iterLoopFunctor i).map g))) := by
  have hs : SSetW.IsWeakEquivalence (toSSet.map (singMap g)) :=
    (StableAdams.SectionedFibrationClassification.SymStab.sing_weak_iff (TopCat.ofHom g.f)).2 hg
  have hI := iterLoopMap_weak i (singMap g) hs
  have e := congrArg toSSet.map (TwoSidedNerveBarComparison.iterSingLoopIso_naturality g i)
  rw [Functor.map_comp, Functor.map_comp] at e
  have h1 := (SSetW.isWeakEquivalence_of_isIso (toSSet.map (TwoSidedNerveBarComparison.iterSingLoopIso W i).hom)).comp hI
  rw [← e] at h1
  exact SSetW.IsWeakEquivalence.of_comp_left
    (SSetW.isWeakEquivalence_of_isIso (toSSet.map (TwoSidedNerveBarComparison.iterSingLoopIso W' i).hom)) h1

theorem chi_weak (i : ℕ) : ∀ (K : PtSSet.{0}) [SSet.KanComplex (toSSet.obj K)],
    SSetW.IsWeakEquivalence (toSSet.map (chi i K)) := by
  induction i with
  | zero => intro K _; exact KanQuillen.isWeakEquivalence_unit _
  | succ i ih =>
    intro K _
    have := PuncturedCellRetraction.kanComplex_mapObj ptCircle K
    change SSetW.IsWeakEquivalence (toSSet.map (chi i (PtSSet.loop K) ≫
      singMap ((iterLoopFunctor i).map (ev K))))
    rw [Functor.map_comp]
    exact (ih (PtSSet.loop K)).comp
      (singMap_iter_weak i (ev K) (TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval K))

/-- **The inner simplicial-loop colimit maps by a weak equivalence to `(Q E)_n`.** -/
theorem colimMap_chiNat_weak (E : Spectrum.{0}) (hE : ∀ m, SSet.KanComplex (toSSet.obj (E.E m)))
    (n : ℕ) : SSetW.IsWeakEquivalence (toSSet.map (colimMap (chiNat E n))) := by
  rw [map_colimMap_eq]
  refine (SSetW.isWeakEquivalence_of_isIso _).comp
    ((KQFiltered.isWeakEquivalence_colimMap_filtered _ fun i => ?_).comp
      (SSetW.isWeakEquivalence_of_isIso _))
  have := hE (n + i)
  exact chi_weak i (E.E (n + i))


/-- **Naive stable triviality makes the inner loop colimits weakly contractible.** -/
theorem inTower_colimit_contractible (E : Spectrum.{0})
    (hE : ∀ m, SSet.KanComplex (toSSet.obj (E.E m)))
    (h : ∀ q : ℤ, IsZero (E.stableHomotopyGroup q)) (n : ℕ) :
    SSetW.IsWeakEquivalence (terminal.from (toSSet.obj (colimit (inTower E n)))) := by
  have h1 := colimMap_chiNat_weak E hE n
  have hz : IsStableWeakEquivalence (Spectrum.toZero E) :=
    (StableHomotopyFiniteProducts.isStableWeakEquivalence_toZero_iff E).2 h
  have h2 := (TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap (Spectrum.toZero E)).1 hz n
  have hT : IsTerminal (toSSet.obj ((qSpectrum Spectrum.zero.{0}).E n)) :=
    (isTerminal_qZero.isTerminalObj (Spectrum.level n) _).isTerminalObj toSSet _
  have : IsIso (terminal.from (toSSet.obj ((qSpectrum Spectrum.zero.{0}).E n))) :=
    isIso_of_isTerminal hT terminalIsTerminal _
  have h3 := SSetW.isWeakEquivalence_of_isIso
    (terminal.from (toSSet.obj ((qSpectrum Spectrum.zero.{0}).E n)))
  have e : terminal.from (toSSet.obj (colimit (inTower E n))) =
      toSSet.map (colimMap (chiNat E n)) ≫ toSSet.map ((qFunctor.map (Spectrum.toZero E)).f n) ≫
        terminal.from _ := terminal.hom_ext _ _
  rw [e]
  exact h1.comp (h2.comp h3)

end

end StableAdams.ConnectiveComplexKTheory.SymStab.Qs
