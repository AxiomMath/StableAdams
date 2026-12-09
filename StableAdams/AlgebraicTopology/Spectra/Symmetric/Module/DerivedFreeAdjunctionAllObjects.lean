module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.DerivedFreeAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.QuillenAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.HomotopyColimit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.SphereShift
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.TrivialCofibration
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived free/forgetful adjunction on all objects

For an arbitrary monoid `K` with `modModel K` (localization `LK`) and the stable model on spectra (`LS`):

* `fibRep M`, `fibRepι M : M ⟶ fibRep M`: the functorial fibrant replacement of a module (`JK`-small object
  factorization of `M ⟶ ⊤`), a module weak equivalence with fibrant target;
* **`derivedFreeHomEquivFib`**: for cofibrant `X` and **every** module `M`,
  `(LK (K ⊗ X) ⟶ LK M) ≃ (LS X ⟶ LS (U M))`;
* `cofRep_isCofibrant`, `isIso_LS_cofRepπ`: the cofibrant replacement `cofRep.obj X` is cofibrant
  and `LS` inverts `cofRepπ.app X`;
* **`derivedRegularHomEquivAll`**: `(LK K ⟶ LK M) ≃ (LS 𝟙 ⟶ LS (U M))` for every module `M`
  (rank one, `regularFreeIso`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

variable {K : SymmetricSpectrum} [MonObj K]

attribute [local instance] stableModelStructure modModel

/-- The fibrant-replacement factorization of `M ⟶ ⊤`. -/
abbrev fibFac (M : ModK K) := (functorialFactorizationData (JK K).rlp.llp (JK K).rlp).factorizationData
  (terminal.from M)

/-- **The fibrant replacement of a module.** -/
abbrev fibRep (M : ModK K) : ModK K := (fibFac M).Z

/-- The replacement map. -/
abbrev fibRepι (M : ModK K) : M ⟶ fibRep M := (fibFac M).i

theorem fibRepι_weak (M : ModK K) : WK K (fibRepι M) := llp_rlp_JK_le_WK K _ (fibFac M).hi

instance fibRep_isFibrant (M : ModK K) : IsFibrant (fibRep M) := by
  have h : FK K (fibFac M).p := by rw [FK_eq_rlp]; exact (fibFac M).hp
  rw [show (fibFac M).p = terminal.from (fibRep M) from terminal.hom_ext _ _] at h
  exact (isFibrant_iff _).2 ((fibration_iff _).2 h)

theorem forget_fibRepι_weak (M : ModK K) : WOmega ((fgK K).map (fibRepι M)) :=
  (forget_weak_iff K _).1 (fibRepι_weak M)

instance isIso_LK_fibRepι (M : ModK K) : IsIso ((LK K).map (fibRepι M)) :=
  Localization.inverts (LK K) (weakEquivalences (ModK K)) _ (fibRepι_weak M)

instance isIso_LS_forget_fibRepι (M : ModK K) : IsIso (LS.map ((fgK K).map (fibRepι M))) :=
  Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (forget_fibRepι_weak M)

instance cofRep_isCofibrant (X : SymmetricSpectrum) : IsCofibrant (cofRep.obj X) :=
  (isCofibrant_iff _).2 ((cofibration_iff _).2 (cofRep_cofibrant X))

instance isIso_LS_cofRepπ (X : SymmetricSpectrum) : IsIso (LS.map (cofRepπ.app X)) :=
  Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (q_WOmega X)

variable {X : SymmetricSpectrum}

/-- **The derived free adjunction for cofibrant `X` and every module `M`.** -/
def derivedFreeHomEquivFib [IsCofibrant X] (M : ModK K) :
    ((LK K).obj ((frK K).obj X) ⟶ (LK K).obj M) ≃ (LS.obj X ⟶ LS.obj ((fgK K).obj M)) :=
  ((Iso.refl _).homCongr (asIso ((LK K).map (fibRepι M)))).trans
    (derivedFreeHomEquiv.trans ((Iso.refl _).homCongr (asIso (LS.map ((fgK K).map (fibRepι M)))).symm))

/-- **Rank one, every module**: maps out of the regular module are underlying derived sphere classes. -/
def derivedRegularHomEquivAll (M : ModK K) :
    ((LK K).obj (Mod.regular K) ⟶ (LK K).obj M) ≃ (LS.obj (𝟙_ SymmetricSpectrum) ⟶ LS.obj ((fgK K).obj M)) :=
  haveI : IsCofibrant (𝟙_ SymmetricSpectrum) := stable_monoidal_model.{0}.1.2
  (((LK K).mapIso (regularFreeIso K)).homCongr (Iso.refl _)).symm.trans (derivedFreeHomEquivFib M)

end StableAdams.ConnectiveComplexKTheory.ModStab
