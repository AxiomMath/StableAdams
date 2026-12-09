module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.ModelStructure
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.TrivialCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.QuillenAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived free/forgetful adjunction on free objects

For an arbitrary monoid `K` in symmetric spectra, with the stable model on spectra (`stableModelStructure`,
localization `LS`) and the transferred model `modModel K` on `K`-modules (localization `LK`):

* `free_isCofibrant`: the free module on a cofibrant spectrum is cofibrant; `forget_isFibrant`: the underlying
  spectrum of a fibrant module is fibrant;
* `mapPathObject`: the forgetful image of a path object (and of a good path object, `mapPathObject_isGood`);
* **`rightHomotopyRel_free_iff`**: for `X` cofibrant and `M` fibrant, `f, g : K ⊗ X ⟶ M` are right homotopic iff
  their adjoints `X ⟶ U M` are;
* **`derivedFreeHomEquiv`**: `(LK (K ⊗ X) ⟶ LK M) ≃ (LS X ⟶ LS (U M))` with **`derivedFreeHomEquiv_map`**:
  `LK f ↦ LS (adjoint f)`, the adjoint being restriction along the literal unit `(λ_ X).inv ≫ η ▷ X`
  (`adjoint_eq_unit`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (K : SymmetricSpectrum) [MonObj K]

attribute [local instance] stableModelStructure

section Inst

attribute [local instance] modModel

/-- The localization of spectra. -/
abbrev LS : SymmetricSpectrum ⥤ (weakEquivalences SymmetricSpectrum).Localization :=
  (weakEquivalences SymmetricSpectrum).Q

/-- The localization of `K`-modules. -/
abbrev LK : ModK K ⥤ (weakEquivalences (ModK K)).Localization := (weakEquivalences (ModK K)).Q

variable {K}

theorem adjoint_eq_unit {X : SymmetricSpectrum} {M : ModK K} (f : (frK K).obj X ⟶ M) :
    (adjK K).homEquiv X M f = (λ_ X).inv ≫ η ▷ X ≫ (fgK K).map f := by
  rw [Adjunction.homEquiv_unit, freeModuleAdjunction_unit_app]
  exact Category.assoc _ _ _

theorem free_isCofibrant (X : SymmetricSpectrum) [IsCofibrant X] : IsCofibrant ((frK K).obj X) := by
  have hX : Cofibration (initial.to X) := (isCofibrant_iff X).1 inferInstance
  have hc : (IK K).rlp.llp ((frK K).map (initial.to X)) := free_cofibration K ((cofibration_iff _).1 hX)
  have hI : IsInitial ((frK K).obj (⊥_ SymmetricSpectrum)) :=
    initialIsInitial.isInitialObj (frK K) _
  exact (isCofibrant_iff_of_isInitial _ hI).2 ((cofibration_iff _).2 hc)

theorem forget_isFibrant (M : ModK K) [IsFibrant M] : IsFibrant ((fgK K).obj M) := by
  have hM : Fibration (terminal.from M) := (isFibrant_iff M).1 inferInstance
  have h1 : FK K (terminal.from M) := (fibration_iff (C := ModK K) _).1 hM
  have hT : IsTerminal ((fgK K).obj (⊤_ ModK K)) := terminalIsTerminal.isTerminalObj (fgK K) _
  exact (isFibrant_iff_of_isTerminal ((fgK K).map (terminal.from M)) hT).2
    ((fibration_iff (C := SymmetricSpectrum) _).2 h1)

theorem weak_forget_ι {M : ModK K} (P : PathObject M) : WOmega ((fgK K).map P.ι) := P.weakEquivalence_ι.mem

/-- The forgetful image of a path object of a module. -/
def mapPathObject {M : ModK K} (P : PathObject M) : PathObject ((fgK K).obj M) where
  P := (fgK K).obj P.P
  p₀ := (fgK K).map P.p₀
  p₁ := (fgK K).map P.p₁
  «ι» := (fgK K).map P.ι
  ι_p₀ := by rw [← Functor.map_comp, P.ι_p₀, CategoryTheory.Functor.map_id]
  ι_p₁ := by rw [← Functor.map_comp, P.ι_p₁, CategoryTheory.Functor.map_id]
  weakEquivalence_ι := ⟨weak_forget_ι P⟩

theorem mapPathObject_isGood {M : ModK K} (P : PathObject M) [P.IsGood] : (mapPathObject P).IsGood := by
  have h : Fibration P.p := PathObject.IsGood.fibration_p
  have hU : J.rlp ((fgK K).map P.p) := (fibration_iff _).1 h
  refine ⟨(fibration_iff _).2 ?_⟩
  have e : (mapPathObject P).p = (fgK K).map P.p ≫ (prodComparison (fgK K) M M) := by
    apply prod.hom_ext
    · rw [PrepathObject.p_fst]
      show (fgK K).map P.p₀ = ((fgK K).map P.p ≫ prodComparison (fgK K) M M) ≫ prod.fst
      rw [Category.assoc, prodComparison_fst, ← Functor.map_comp, PrepathObject.p_fst]
    · rw [PrepathObject.p_snd]
      show (fgK K).map P.p₁ = ((fgK K).map P.p ≫ prodComparison (fgK K) M M) ≫ prod.snd
      rw [Category.assoc, prodComparison_snd, ← Functor.map_comp, PrepathObject.p_snd]
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ hU (MorphismProperty.of_isIso _ _)

variable {X : SymmetricSpectrum} {M : ModK K}

theorem rightHomotopyRel_free_of {f g : (frK K).obj X ⟶ M} (h : RightHomotopyRel f g) :
    RightHomotopyRel ((adjK K).homEquiv X M f) ((adjK K).homEquiv X M g) := by
  obtain ⟨P, ⟨h⟩⟩ := h
  refine ⟨mapPathObject P, ⟨{ h := (adjK K).homEquiv X P.P h.h, h₀ := ?_, h₁ := ?_ }⟩⟩
  · change (adjK K).homEquiv X P.P h.h ≫ (fgK K).map P.p₀ = _
    rw [← Adjunction.homEquiv_naturality_right, h.h₀]
  · change (adjK K).homEquiv X P.P h.h ≫ (fgK K).map P.p₁ = _
    rw [← Adjunction.homEquiv_naturality_right, h.h₁]

theorem rightHomotopyRel_free_iff [IsCofibrant X] [IsFibrant M] (f g : (frK K).obj X ⟶ M) :
    RightHomotopyRel f g ↔ RightHomotopyRel ((adjK K).homEquiv X M f) ((adjK K).homEquiv X M g) := by
  refine ⟨rightHomotopyRel_free_of, fun h => ?_⟩
  have := forget_isFibrant M
  obtain ⟨Q, hQ⟩ := PathObject.exists_very_good M
  have : Q.IsGood := inferInstance
  have := mapPathObject_isGood Q
  let h' := h.rightHomotopy (mapPathObject Q)
  let k : X ⟶ (fgK K).obj Q.P := h'.h
  have k0 : k ≫ (fgK K).map Q.p₀ = (adjK K).homEquiv X M f := h'.h₀
  have k1 : k ≫ (fgK K).map Q.p₁ = (adjK K).homEquiv X M g := h'.h₁
  refine ⟨Q, ⟨{ h := ((adjK K).homEquiv X Q.P).symm k, h₀ := ?_, h₁ := ?_ }⟩⟩
  · apply ((adjK K).homEquiv X M).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact k0
  · apply ((adjK K).homEquiv X M).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact k1

/-- Right homotopy classes of maps out of a free module are right homotopy classes of adjoints. -/
def freeHomotopyClassEquiv [IsCofibrant X] [IsFibrant M] :
    RightHomotopyClass ((frK K).obj X) M ≃ RightHomotopyClass X ((fgK K).obj M) :=
  Quot.congr ((adjK K).homEquiv X M) (fun f g => rightHomotopyRel_free_iff f g)

/-- **The derived free/forgetful adjunction on free objects.** -/
def derivedFreeHomEquiv [IsCofibrant X] [IsFibrant M] :
    ((LK K).obj ((frK K).obj X) ⟶ (LK K).obj M) ≃ (LS.obj X ⟶ LS.obj ((fgK K).obj M)) :=
  have := free_isCofibrant (K := K) X
  have := forget_isFibrant M
  (Equiv.ofBijective _ (bijective_rightHomotopyClassToHom (LK K) (X := (frK K).obj X) (Y := M))).symm.trans
    (freeHomotopyClassEquiv.trans
      (Equiv.ofBijective _ (bijective_rightHomotopyClassToHom LS (X := X) (Y := (fgK K).obj M))))

theorem derivedFreeHomEquiv_map [IsCofibrant X] [IsFibrant M] (f : (frK K).obj X ⟶ M) :
    derivedFreeHomEquiv ((LK K).map f) = LS.map ((λ_ X).inv ≫ η ▷ X ≫ (fgK K).map f) := by
  have := free_isCofibrant (K := K) X
  have := forget_isFibrant M
  unfold derivedFreeHomEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply]
  have : (Equiv.ofBijective _ (bijective_rightHomotopyClassToHom (LK K) (X := (frK K).obj X) (Y := M))).symm
      ((LK K).map f) = RightHomotopyClass.mk f := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [this, ← adjoint_eq_unit]
  rfl

end Inst

end StableAdams.ConnectiveComplexKTheory.ModStab
