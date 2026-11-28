module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Restriction
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedReplete
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverseTwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMapMono
import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionInnerAnodyne
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hammock universal property makes the original restriction a trivial fibration on cores

For a relative category `(A, W)` and a quasicategory `E`:

* **`HammockUPAt W E`**: the statement of `hammock-coherent-nerve-localization-universal-property` at
  the target `E` — the actual restriction `ℓ_A^* : E^{L(A, W)} → E^{NA}_W` (`CTest.resW`, the lift of
  precomposition with `ℓ_A` into the full marked subquasicategory) is a categorical equivalence of the
  full functor quasicategories (`CET.T2`: an actual inverse up to `J`-homotopies, equivalently the
  core tests `T1`, `T3`, `T4`);
* `coreMarkedIso`: `core(E^{NA}_W) ≅ coreW W E` (the marked subobject is full: its equivalence edges
  are the ambient ones);
* `pW_eq`: `p_{A,E} = core(ℓ_A^*) ≫ coreMarkedIso.hom`;
* `pW_fibration`: `p_{A,E}` is a Kan fibration (core restriction along the monomorphism `ℓ_A`,
  `ell_mono`, is one, and the marked core is a subcomplex of the target core);
* `pW_weak`: under `HammockUPAt W E`, `p_{A,E}` is a weak equivalence;
* **`restrictionCoreTrivFib_of_universal`**: `HammockUPAt W E → RestrictionCoreTrivFib W E`
  (record `localization-restriction-core-trivial-fibration`, lifting form).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun
  StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction

/-! ### Lifting through a monomorphism of targets -/

lemma rlp_of_comp_mono {T : MorphismProperty SSet.{u}} {X Y Y' : SSet.{u}} (p : X ⟶ Y) (i : Y ⟶ Y')
    (hi : Mono i) (h : T.rlp (p ≫ i)) : T.rlp p := by
  intro K L j hj
  constructor
  intro a b sq
  have sq' : CommSq a j (p ≫ i) (b ≫ i) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  have := h j hj
  refine ⟨⟨{ l := sq'.lift, fac_left := sq'.fac_left, fac_right := ?_ }⟩⟩
  rw [← cancel_mono i, Category.assoc]
  exact sq'.fac_right

/-! ### The marked core -/

section MarkedCore

variable {K E : SSet.{u}} [E.Quasicategory] (S : Set (K _⦋1⦌))

lemma isEquivEdge_of_sub {M : (Fun K E).Subcomplex} [(M : SSet.{u}).Quasicategory] (hM : CTest.IsFull M)
    {U : SimplexCategoryᵒᵖ} (σ : (M : SSet.{u}).obj U) (α : ⦋1⦌ ⟶ U.unop)
    (h : IsEquivEdge (SSet.Edge.mk' ((Fun K E).map α.op σ.1))) :
    IsEquivEdge (SSet.Edge.mk' ((M : SSet.{u}).map α.op σ)) := by
  have h1 : CTest.EqE (SSet.yonedaEquiv.symm ((M : SSet.{u}).map α.op σ) ≫ M.ι) := by
    refine (isEquivEdge_congr _ _ ?_).1 h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h2 := CTest.eqE_of_full hM _ h1
  exact (isEquivEdge_congr _ _ (Equiv.apply_symm_apply _ _)).1 h2

/-- `core(E^K_S) ⟶ E^K_S ∩ core(E^K)`. -/
def coreMarkedHom : (core (markedFun K S E : SSet.{u}) : SSet.{u}) ⟶
    ((markedFun K S E ⊓ core (Fun K E) : (Fun K E).Subcomplex) : SSet.{u}) :=
  Subcomplex.lift ((core _).ι ≫ (markedFun K S E).ι) (by
    rintro U _ ⟨σ, rfl⟩
    refine ⟨σ.1.2, fun α => ?_⟩
    change IsEquivEdge (SSet.Edge.mk' ((Fun K E).map α.op ((markedFun K S E).ι.app _ σ.1)))
    rw [← NatTrans.naturality_apply]
    exact (isEquivEdge_congr ((SSet.Edge.mk' _).map (markedFun K S E).ι) (SSet.Edge.mk' _) rfl).1
      (isEquivEdge_map _ (σ.2 α)))

/-- `E^K_S ∩ core(E^K) ⟶ core(E^K_S)`. -/
def coreMarkedInv : ((markedFun K S E ⊓ core (Fun K E) : (Fun K E).Subcomplex) : SSet.{u}) ⟶
    (core (markedFun K S E : SSet.{u}) : SSet.{u}) :=
  Subcomplex.lift (Subcomplex.homOfLE inf_le_left) (by
    rintro U _ ⟨σ, rfl⟩ α
    exact isEquivEdge_of_sub (CTest.isFull_marked K S E) _ α (σ.2.2 α))

/-- **`core(E^K_S) ≅ E^K_S ∩ core(E^K)`.** -/
def coreMarkedIso : (core (markedFun K S E : SSet.{u}) : SSet.{u}) ≅
    ((markedFun K S E ⊓ core (Fun K E) : (Fun K E).Subcomplex) : SSet.{u}) where
  hom := coreMarkedHom S
  inv := coreMarkedInv S
  hom_inv_id := by
    rw [← cancel_mono (core _).ι, ← cancel_mono (markedFun K S E).ι]
    rfl
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _)]
    rfl

end MarkedCore

/-! ### The original restriction on cores -/

section Restriction

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]
  (E : SSet.{max u v}) [E.Quasicategory]

/-- **The actual restriction** `ℓ_A^* : E^{L(A, W)} → E^{NA}_W`. -/
abbrev resL : Fun (LL W) E ⟶ (markedFun (nerve A) (markN W) E : SSet.{max u v}) :=
  CTest.resW (ell W) (markN W) (ell_marked W) E

/-- **`hammock-coherent-nerve-localization-universal-property` at the target `E`**: the actual
restriction `ℓ_A^* : E^{L(A, W)} → E^{NA}_W` is a categorical equivalence of the full functor
quasicategories (an actual inverse up to `J`-homotopies). -/
def HammockUPAt : Prop := CET.T2 (resL W E)

/-- **`hammock-coherent-nerve-localization-universal-property`**: for every quasicategory `E` in the
universe of `L(A, W)`, `ℓ_A^*` is a categorical equivalence. -/
def HammockUP : Prop := ∀ (E : SSet.{max u v}) [E.Quasicategory], HammockUPAt W E

/-- `p_{A,E} = core(ℓ_A^*) ≫ (core(E^{NA}_W) ≅ coreW)`. -/
theorem pW_eq : pW W E = coreMap (resL W E) ≫
    ((coreMarkedIso (E := E) (markN W)).hom : _ ⟶ (coreW W E : SSet.{max u v})) := by
  exact (cancel_mono (coreW W E).ι).1 rfl

/-- `p_{A,E}` followed by `coreW ⊆ core(E^{NA})` is the core restriction along `ℓ_A`. -/
theorem pW_incl : pW W E ≫ Subcomplex.homOfLE (inf_le_right : coreW W E ≤ core (Fun (nerve A) E)) =
    CoreRes.cr E (ell W) := by
  exact (cancel_mono (core (Fun (nerve A) E)).ι).1 rfl

/-- **`p_{A,E}` is a Kan fibration.** -/
theorem pW_fibration : SSet.modelCategoryQuillen.J.rlp (pW W E) := by
  have h := (quasicategory_core_restriction_and_spine E).1 (ell W)
  rw [HomotopicalAlgebra.fibration_iff, ← pW_incl] at h
  exact rlp_of_comp_mono _ _ (mono_of_mono_fac (Subcomplex.homOfLE_ι _)) h

/-- **Under the hammock universal property at `E`, `p_{A,E}` is a weak equivalence.** -/
theorem pW_weak (h : HammockUPAt W E) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pW W E) := by
  rw [pW_eq]
  exact (coreMap_weak_of_t2 h).comp
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (coreMarkedIso (E := E) (markN W)).hom)

/-- **`localization-restriction-core-trivial-fibration` from the hammock universal property**: if
`ℓ_A^* : E^{L(A, W)} → E^{NA}_W` is a categorical equivalence, the original restriction
`p_{A,E} : 𝓕(L(A, W), E) ⟶ core(E^{NA}_W)` is a Kan fibration and a weak equivalence, and lifts
against every monomorphism. -/
theorem restrictionCoreTrivFib_of_universal (h : HammockUPAt W E) : RestrictionCoreTrivFib W E :=
  KQ.rlp_mono_of_trivialFibration _ (pW_fibration W E) (pW_weak W E h)

end Restriction

end StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty
