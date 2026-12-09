module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Unit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.PolygonalCircle
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarSwap
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantDegreeMapLocal
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Level
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.StableEquivalence
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.PolygonCollapse
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.FibrantLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitFunctoriality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.SmashCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductAxiom
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal CategoryTheory.eHomEquiv

/-!
# `p`-locality of a stable-fibrant representative is invertibility of the first-factor scalar

Notation: `F₁K = F_1 K`, `d_s : C_s ⟶ C` the degree-`s` polygon map, `a_s : C_s ⟶ C` the polygon collapse
(a weak equivalence), `λ₀' : F₁C ⟶ 𝕊` the stable shift, `ω = omegaRep` the functorial
injective `Ω`-replacement with unit `η`. The **first-factor multiplication by `s`** on a spectrum `X` is
`F₁d_s ▷ X : F₁C_s ∧ X ⟶ F₁C ∧ X`, compared with `F₁C ∧ X` through the stable equivalence `F₁a_s ▷ X`.

* `tensor_cof`: cofibrant objects are closed under `∧`;
* `pre_levelW_of_WOmega`: `[f, W]` is a level equivalence for a stable equivalence `f` between
  cofibrant spectra and `J`-fibrant `W`;
* `theta B X : X ⟶ [B, ω(B ∧ X)]` (coevaluation followed by `η`) and `theta_swap`;
* `theta_unit_WOmega`, `theta_F1C_WOmega`, `theta_F1Cs_WOmega`: `theta` is a stable equivalence at `𝕊`, `F₁C`,
  `F₁C_s` (cofibrant `X`);
* `levelW_of_ihom_F1Cs`: `[F₁C_s, -]` reflects level equivalences between `J`-fibrant spectra;
* **`scalar_swap_iff`**: for cofibrant `X`, `F₁d_s ▷ X ∈ W_Ω ↔ [F₁d_s, ω(F₁C ∧ X)] ∈ W_Ω`;
* **`rlp_Jp_iff_scalar`**: for cofibrant `X` and **any** stable-fibrant representative `u : X ⟶ V`
  (`u ∈ W_Ω`, `V` `J`-fibrant), `V` is `J_p`-fibrant iff the first-factor multiplication `F₁d_s ▷ X` is a stable
  equivalence for every `s > 0` prime to `p`;
* `scalar_WOmega_of_local`: on a cofibrant `J_p`-fibrant `R`, `F₁d_s ▷ R ∈ W_Ω`;
* **`scalar_first_factor`**: `F₁d_s ▷ (R ∧ Y) = α⁻¹ ≫ (F₁d_s ▷ R) ▷ Y ≫ α` and it is a stable equivalence;
* **`smash_local_rep_rlp_Jp`**: for cofibrant `J_p`-fibrant `R`, cofibrant `Y` and any stable-fibrant
  representative `V` of `R ∧ Y`, `V` is `J_p`-fibrant. No level-Kan or `Ω` property of `R ∧ Y` is assumed.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.SSetW

/-! ### Cofibrancy and level equivalences of cotensors -/

/-- **Cofibrant spectra are closed under the smash product.** -/
theorem tensor_cof {A B : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    (hB : genI.rlp.llp (initial.to B)) : genI.rlp.llp (initial.to (A ⊗ B)) := by
  have h := pp_llp_genI (initialIsInitial.to A) (initial.to B) hA hB
  have h' : genI.rlp.llp (A ◁ initial.to B) :=
    (MorphismProperty.arrow_mk_iso_iff (genI.rlp.llp)
      (ppInitIso' (CategoryTheory.Arrow.mk (initial.to B)) initialIsInitial (W := A))).1 h
  have : IsIso (initial.to (A ⊗ ⊥_ SymmetricSpectrum)) :=
    isIso_of_isInitial initialIsInitial (tensorInitial A initialIsInitial) _
  have e : initial.to (A ⊗ B) = initial.to (A ⊗ ⊥_ SymmetricSpectrum) ≫ (A ◁ initial.to B) :=
    initial.hom_ext _ _
  rw [e]
  exact genI.rlp.llp.comp_mem _ _ (MorphismProperty.llp_of_isIso _ _) h'

/-- Level equivalences: two-out-of-three along a commutative square with level-equivalence verticals. -/
theorem levelW_iff_of_sq {P Q R S : SymmetricSpectrum} {a : P ⟶ Q} {e1 : Q ⟶ S} {e2 : P ⟶ R} {b : R ⟶ S}
    (h : a ≫ e1 = e2 ≫ b) (w1 : levelW e1) (w2 : levelW e2) : levelW a ↔ levelW b :=
  forall_congr' fun n => weak_iff_of_square (by rw [← lev_comp, ← lev_comp, h]) (w1 n) (w2 n)

/-- **`[f, W]` is a level equivalence** for a stable equivalence `f` between cofibrant spectra and a
`J`-fibrant `W`. -/
theorem pre_levelW_of_WOmega {A B : SymmetricSpectrum} (f : A ⟶ B) (hA : genI.rlp.llp (initial.to A))
    (hB : genI.rlp.llp (initial.to B)) (hf : WOmega f) {W : SymmetricSpectrum}
    (hW : J.rlp (terminal.from W)) : levelW ((pre f).app W) := by
  intro n
  have hn : genI.rlp.llp (initial.to (Wa n)) := free_cof_initial n (𝟙_ PointedSSet.{0})
  have h1 : WOmega (f ▷ Wa n) := whiskerRight_WOmega_of_cof hn f hA hB hf
  have h2 : IsWeakEquivalence (mapPre (f ▷ Wa n) W).right :=
    (WOmega_iff_of_cof (f ▷ Wa n) (tensor_cof hA hn) (tensor_cof hB hn)).1 h1 W hW
  exact (weak_lev_iff n _).2 ((pre_lev_iff f W n).2 h2)

/-- A stable equivalence between `J`-fibrant spectra is a level equivalence, packaged. -/
theorem levelW_omegaRep_map {X X' : SymmetricSpectrum} (f : X ⟶ X') (hf : WOmega f) :
    levelW (omegaRep.map f) :=
  levelW_of_WOmega_of_rlp_terminal _ ((WOmega_iff_WOmega_omegaRep f).1 hf) (omegaRep_rlp X) (omegaRep_rlp X')

/-! ### The coevaluation comparison `theta` -/

/-- `theta B X : X ⟶ [B, ω(B ∧ X)]`, the coevaluation followed by the replacement unit. -/
def theta (B X : SymmetricSpectrum) : X ⟶ (ihom B).obj (omegaRep.obj (B ⊗ X)) :=
  (ihom.coev B).app X ≫ (ihom B).map (omegaRepη.app (B ⊗ X))

/-- **The swap identity**: `theta B' X ≫ [g, ω(B' ∧ X)] = theta B X ≫ [B, ω(g ▷ X)]`. -/
theorem theta_swap {B B' : SymmetricSpectrum} (g : B ⟶ B') (X : SymmetricSpectrum) :
    theta B' X ≫ (pre g).app (omegaRep.obj (B' ⊗ X)) = theta B X ≫ (ihom B).map (omegaRep.map (g ▷ X)) :=
  coev_swap g X _ _ _ (omegaRepη_natural (g ▷ X)).symm

theorem theta_unit_eq (X : SymmetricSpectrum) :
    theta (𝟙_ SymmetricSpectrum) X =
      ((λ_ X).inv ≫ omegaRepη.app (𝟙_ SymmetricSpectrum ⊗ X)) ≫ IhomComp.unitHom _ := by
  rw [theta, coev_unit_eq, Category.assoc, ← Functor.map_comp, ← IhomComp.unitHom_natural]

/-- `theta` at the unit is a stable equivalence (any `X`). -/
theorem theta_unit_WOmega (X : SymmetricSpectrum) : WOmega (theta (𝟙_ SymmetricSpectrum) X) := by
  rw [theta_unit_eq]
  exact WOmega.comp_mem _ _ (WOmega.comp_mem _ _ (WOmega.of_iso (λ_ X).symm) (omegaRepη_WOmega _))
    (WOmega.of_iso (asIso (IhomComp.unitHom _)))

theorem lam0'_WOmega : WOmega lam0' :=
  WOmega.comp_mem _ _ (lam_WOmega 0) (WOmega.of_iso _)

/-- Generic: `theta B X` is a stable equivalence if `theta B' X` is, along a stable equivalence `g : B ⟶ B'`
of cofibrant spectra (`X` cofibrant), with `[B, -]` preserving level equivalences of `J`-fibrant spectra. -/
theorem theta_WOmega_of {B B' : SymmetricSpectrum} (g : B ⟶ B') (hB : genI.rlp.llp (initial.to B))
    (hB' : genI.rlp.llp (initial.to B')) (hg : WOmega g) {X : SymmetricSpectrum}
    (hX : genI.rlp.llp (initial.to X)) (h' : WOmega (theta B' X))
    (hcot : levelW ((ihom B).map (omegaRep.map (g ▷ X)))) : WOmega (theta B X) := by
  have h1 : levelW ((pre g).app (omegaRep.obj (B' ⊗ X))) :=
    pre_levelW_of_WOmega g hB hB' hg (omegaRep_rlp _)
  have h3 : WOmega (theta B' X ≫ (pre g).app (omegaRep.obj (B' ⊗ X))) :=
    WOmega.comp_mem _ _ h' (levelW_le_WOmega _ h1)
  rw [theta_swap] at h3
  exact WOmega.of_postcomp _ _ (levelW_le_WOmega _ hcot) h3

/-- **`theta` at `F₁C` is a stable equivalence** (cofibrant `X`). -/
theorem theta_F1C_WOmega {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) :
    WOmega (theta F1C X) :=
  theta_WOmega_of lam0' (free_cof_initial 1 _) unit_cof lam0'_WOmega hX (theta_unit_WOmega X)
    (cot_levelW 1 _ _ (omegaRep_levelKan _) (omegaRep_levelKan _)
      (levelW_omegaRep_map _ (whiskerRight_WOmega_of_cof hX lam0' (free_cof_initial 1 _) unit_cof lam0'_WOmega)))

/-- `F₁a_s` is a level, hence stable, equivalence. -/
theorem F1aPoly_WOmega (s : ℕ) (hs : 0 < s) : WOmega ((freeSpectrum 1).map (aPoly s hs)) :=
  levelW_le_WOmega _ (freeMap_levelW_of_weak 1 (aPoly s hs) (aPoly_weak s hs))

/-- **`theta` at `F₁C_s` is a stable equivalence** (cofibrant `X`). -/
theorem theta_F1Cs_WOmega (s : ℕ) (hs : 0 < s) {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) :
    WOmega (theta ((freeSpectrum 1).obj (Cpoly s hs)) X) :=
  theta_WOmega_of ((freeSpectrum 1).map (aPoly s hs)) (free_cof_initial 1 _) (free_cof_initial 1 _)
    (F1aPoly_WOmega s hs) hX (theta_F1C_WOmega hX)
    (cot_levelW 1 _ _ (omegaRep_levelKan _) (omegaRep_levelKan _)
      (levelW_omegaRep_map _ (whiskerRight_WOmega_of_cof hX _ (free_cof_initial 1 _) (free_cof_initial 1 _)
        (F1aPoly_WOmega s hs))))

/-- **`[F₁C_s, -]` reflects level equivalences between `J`-fibrant spectra** (`[F₁a_s, -]` and the
level equivalence `r_W : W ⟶ [F₁C, W]`). -/
theorem levelW_of_ihom_F1Cs (s : ℕ) (hs : 0 < s) {W W' : SymmetricSpectrum} (f : W ⟶ W')
    (hW : J.rlp (terminal.from W)) (hW' : J.rlp (terminal.from W'))
    (h : levelW ((ihom ((freeSpectrum 1).obj (Cpoly s hs))).map f)) : levelW f := by
  have sq := pre_comm_ihom_map ((freeSpectrum 1).map (aPoly s hs)) f
  have hC : levelW ((ihom F1C).map f) :=
    (levelW_iff_of_sq sq.symm
      (pre_levelW_of_WOmega _ (free_cof_initial 1 _) (free_cof_initial 1 _) (F1aPoly_WOmega s hs) hW')
      (pre_levelW_of_WOmega _ (free_cof_initial 1 _) (free_cof_initial 1 _) (F1aPoly_WOmega s hs) hW)).2 h
  exact (levelW_iff_of_sq (rMap_natural f).symm (rMap_levelW_of_rlp_J hW') (rMap_levelW_of_rlp_J hW)).2 hC

/-! ### The scalar swap -/

/-- **The scalar swap.** For cofibrant `X`, the first-factor multiplication `F₁d_s ▷ X` is a stable equivalence
iff the contravariant multiplication `[F₁d_s, ω(F₁C ∧ X)]` is. -/
theorem scalar_swap_iff (s : ℕ) (hs : 0 < s) {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) :
    WOmega ((freeSpectrum 1).map (dPoly s hs) ▷ X) ↔
      WOmega ((pre ((freeSpectrum 1).map (dPoly s hs))).app (omegaRep.obj (F1C ⊗ X))) := by
  have sw : theta F1C X ≫ (pre ((freeSpectrum 1).map (dPoly s hs))).app (omegaRep.obj (F1C ⊗ X)) =
      theta ((freeSpectrum 1).obj (Cpoly s hs)) X ≫ (ihom ((freeSpectrum 1).obj (Cpoly s hs))).map (omegaRep.map ((freeSpectrum 1).map (dPoly s hs) ▷ X)) :=
    theta_swap ((freeSpectrum 1).map (dPoly s hs)) X
  have hT : WOmega (theta ((freeSpectrum 1).obj (Cpoly s hs)) X) := theta_F1Cs_WOmega s hs hX
  have hT1 : WOmega (theta F1C X) := theta_F1C_WOmega hX
  constructor
  · intro h
    have h1 : levelW (omegaRep.map ((freeSpectrum 1).map (dPoly s hs) ▷ X)) := levelW_omegaRep_map ((freeSpectrum 1).map (dPoly s hs) ▷ X) h
    have h2 : levelW ((ihom ((freeSpectrum 1).obj (Cpoly s hs))).map (omegaRep.map ((freeSpectrum 1).map (dPoly s hs) ▷ X))) :=
      cot_levelW 1 (Cpoly s hs) _ (omegaRep_levelKan _) (omegaRep_levelKan _) h1
    have h3 : WOmega (theta ((freeSpectrum 1).obj (Cpoly s hs)) X ≫
        (ihom ((freeSpectrum 1).obj (Cpoly s hs))).map (omegaRep.map ((freeSpectrum 1).map (dPoly s hs) ▷ X))) :=
      WOmega.comp_mem _ _ hT (levelW_le_WOmega _ h2)
    rw [← sw] at h3
    exact WOmega.of_precomp _ _ hT1 h3
  · intro h
    have h3 : WOmega (theta F1C X ≫ (pre ((freeSpectrum 1).map (dPoly s hs))).app (omegaRep.obj (F1C ⊗ X))) := WOmega.comp_mem _ _ hT1 h
    rw [sw] at h3
    have h4 : WOmega ((ihom ((freeSpectrum 1).obj (Cpoly s hs))).map (omegaRep.map ((freeSpectrum 1).map (dPoly s hs) ▷ X))) := WOmega.of_precomp _ _ hT h3
    have hJ1 : J.rlp (terminal.from ((ihom ((freeSpectrum 1).obj (Cpoly s hs))).obj
        (omegaRep.obj ((freeSpectrum 1).obj (Cpoly s hs) ⊗ X)))) :=
      rlp_J_ihom_of_cof (free_cof_initial 1 (Cpoly s hs)) (omegaRep_rlp _)
    have hJ2 : J.rlp (terminal.from ((ihom ((freeSpectrum 1).obj (Cpoly s hs))).obj (omegaRep.obj (F1C ⊗ X)))) :=
      rlp_J_ihom_of_cof (free_cof_initial 1 (Cpoly s hs)) (omegaRep_rlp _)
    have h5 : levelW ((ihom ((freeSpectrum 1).obj (Cpoly s hs))).map (omegaRep.map ((freeSpectrum 1).map (dPoly s hs) ▷ X))) :=
      levelW_of_WOmega_of_rlp_terminal _ h4 hJ1 hJ2
    have h6 : levelW (omegaRep.map ((freeSpectrum 1).map (dPoly s hs) ▷ X)) := levelW_of_ihom_F1Cs s hs _ (omegaRep_rlp _) (omegaRep_rlp _) h5
    exact (WOmega_iff_WOmega_omegaRep ((freeSpectrum 1).map (dPoly s hs) ▷ X)).2 (levelW_le_WOmega _ h6)

/-- `J_p`-fibrancy of `ω(F₁C ∧ X)` is invertibility of every prime-to-`p` first-factor scalar. -/
theorem rlp_Jp_omegaRep_iff (p : ℕ) {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) :
    (Jp p).rlp (terminal.from (omegaRep.obj (F1C ⊗ X))) ↔
      ∀ s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}, WOmega ((freeSpectrum 1).map (dPoly s.1 s.2.1) ▷ X) := by
  rw [rlp_Jp_iff_pre_levelW p (omegaRep_rlp _)]
  refine forall_congr' fun s => ⟨fun h => (scalar_swap_iff s.1 s.2.1 hX).2 (levelW_le_WOmega _ h),
    fun h => levelW_of_WOmega_of_rlp_terminal _ ((scalar_swap_iff s.1 s.2.1 hX).1 h)
      (rlp_J_ihom_of_cof (free_cof_initial 1 _) (omegaRep_rlp _))
      (rlp_J_ihom_of_cof (free_cof_initial 1 _) (omegaRep_rlp _))⟩

theorem levelKan_of_rlp_J {V : SymmetricSpectrum} (hV : J.rlp (terminal.from V)) : IsLevelKan V :=
  ((rlp_genJ_terminal_iff_omega V).1 hV).1

/-- **`p`-locality of a stable-fibrant representative is invertibility of the first-factor scalar.** For cofibrant
`X` and any stable equivalence `u : X ⟶ V` to a `J`-fibrant `V`: `V` is `J_p`-fibrant iff `F₁d_s ▷ X ∈ W_Ω` for
every `s > 0` prime to `p`. -/
theorem rlp_Jp_iff_scalar (p : ℕ) {X V : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) (u : X ⟶ V)
    (hu : WOmega u) (hV : J.rlp (terminal.from V)) :
    (Jp p).rlp (terminal.from V) ↔
      ∀ s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}, WOmega ((freeSpectrum 1).map (dPoly s.1 s.2.1) ▷ X) := by
  have w1 : levelW (omegaRepη.app V) :=
    levelW_of_WOmega_of_rlp_terminal _ (omegaRepη_WOmega V) hV (omegaRep_rlp V)
  have hc : WOmega ((lam0' ▷ X) ≫ (λ_ X).hom ≫ u) :=
    WOmega.comp_mem _ _ (whiskerRight_WOmega_of_cof hX lam0' (free_cof_initial 1 _) unit_cof lam0'_WOmega)
      (WOmega.comp_mem _ _ (WOmega.of_iso _) hu)
  have w2 := levelW_omegaRep_map _ hc
  have i1 : (Jp p).rlp (terminal.from V) ↔ (Jp p).rlp (terminal.from (omegaRep.obj V)) :=
    rlp_genJp_terminal_iff_of_levelW p (omegaRepη.app V) w1 (levelKan_of_rlp_J hV) (omegaRep_levelKan V)
  have i2 : (Jp p).rlp (terminal.from (omegaRep.obj (F1C ⊗ X))) ↔ (Jp p).rlp (terminal.from (omegaRep.obj V)) :=
    rlp_genJp_terminal_iff_of_levelW p _ w2 (omegaRep_levelKan _) (omegaRep_levelKan V)
  exact i1.trans (i2.symm.trans (rlp_Jp_omegaRep_iff p hX))

/-! ### The first factor of `R ∧ Y` -/

/-- **On a cofibrant `J_p`-fibrant `R` every prime-to-`p` first-factor scalar is a stable equivalence.** -/
theorem scalar_WOmega_of_local (p : ℕ) {R : SymmetricSpectrum} (hR : genI.rlp.llp (initial.to R))
    (hRp : (Jp p).rlp (terminal.from R)) (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}) :
    WOmega ((freeSpectrum 1).map (dPoly s.1 s.2.1) ▷ R) :=
  (rlp_Jp_iff_scalar p hR (𝟙 R) (WOmega.id R) (rlp_J_of_rlp_Jp p hRp)).1 hRp s

/-- **Multiplication on `R ∧ Y` is the first-factor action**, and it is a stable equivalence when `R` is
cofibrant and `J_p`-fibrant and `Y` is cofibrant. -/
theorem scalar_first_factor (p : ℕ) {R Y : SymmetricSpectrum} (hR : genI.rlp.llp (initial.to R))
    (hRp : (Jp p).rlp (terminal.from R)) (hY : genI.rlp.llp (initial.to Y))
    (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}) :
    (freeSpectrum 1).map (dPoly s.1 s.2.1) ▷ (R ⊗ Y) =
        (α_ _ R Y).inv ≫ ((freeSpectrum 1).map (dPoly s.1 s.2.1) ▷ R) ▷ Y ≫ (α_ _ R Y).hom ∧
      WOmega ((freeSpectrum 1).map (dPoly s.1 s.2.1) ▷ (R ⊗ Y)) := by
  have e := MonoidalCategory.whiskerRight_tensor ((freeSpectrum 1).map (dPoly s.1 s.2.1)) R Y
  refine ⟨e, ?_⟩
  rw [e]
  exact WOmega.comp_mem _ _ (WOmega.of_iso (α_ _ R Y).symm)
    (WOmega.comp_mem _ _ (whiskerRight_WOmega_of_cof hY _ (tensor_cof (free_cof_initial 1 _) hR)
      (tensor_cof (free_cof_initial 1 _) hR) (scalar_WOmega_of_local p hR hRp s)) (WOmega.of_iso _))

/-- **Every stable-fibrant representative of `R ∧ Y` is `J_p`-fibrant** for cofibrant `J_p`-fibrant `R` and
cofibrant `Y` (no level-Kan, `Ω` or locality hypothesis on `R ∧ Y`). -/
theorem smash_local_rep_rlp_Jp (p : ℕ) {R Y V : SymmetricSpectrum} (hR : genI.rlp.llp (initial.to R))
    (hRp : (Jp p).rlp (terminal.from R)) (hY : genI.rlp.llp (initial.to Y)) (u : R ⊗ Y ⟶ V) (hu : WOmega u)
    (hV : J.rlp (terminal.from V)) : (Jp p).rlp (terminal.from V) :=
  (rlp_Jp_iff_scalar p (tensor_cof hR hY) u hu hV).2 fun s => (scalar_first_factor p hR hRp hY s).2

end StableAdams.SmashingLocalization
