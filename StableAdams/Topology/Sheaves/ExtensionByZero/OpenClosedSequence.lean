/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
import StableAdams.Topology.Sheaves.DirectImage.InverseImageStalk
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The open–closed dévissage sequence of an analytic sheaf

Let `i : Z ⟶ Y` be an injective map of spaces that is closed with finite, fibre-separated fibres (`IsFiniteClosed`),
for instance the inclusion of the branch divisor `D^an ⊆ ℂ^d`, and let `F` be an abelian sheaf on `Y` (in our
application `F = π_* 𝔽_p`). The adjunction unit `F ⟶ i_* i^* F` is an **epimorphism** (`epi_cUnit`). On stalks it
is the iso `F_{i x} ≅ (i^* F)_x` (cp-FA `uStalkTop`) at points of `Z`, and its target is zero elsewhere (cp-FA
stalk-product iso). With `j_! j^* F := ker(F ⟶ i_* i^* F)` (`jShriek`), this gives the short exact dévissage
sequence `0 ⟶ j_! j^* F ⟶ F ⟶ i_* i^* F ⟶ 0` (`closedOpenSeq_shortExact`). It is the first step of the
constructible dévissage along the branch divisor; its quotient term is the coefficient on the lower-dimensional
divisor, handled through `i_*`.

* `cUnit`, **`epi_cUnit`**;
* `jShriek`, `closedOpenSeq`, **`closedOpenSeq_shortExact`**.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

variable {Z Y : TopCat.{0}} (i : Z ⟶ Y)

/-- The adjunction unit `F ⟶ i_* i^* F`. -/
def cUnit (F : OSh Y) : F ⟶ (oPush i).obj ((oPull i).obj F) := (oAdj i).unit.app F

/-- **The unit of a closed injective finite map is an epimorphism of sheaves.** -/
theorem epi_cUnit (hi : IsFiniteClosed i) (hinj : Function.Injective i) (F : OSh Y) : Epi (cUnit i F) := by
  apply epi_of_epi_stalk
  intro y
  by_cases hy : ∃ x, i x = y
  · obtain ⟨x, rfl⟩ := hy
    let s := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i x)).map (cUnit i F).hom
    let sp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i x)).obj ((oPush i).obj ((oPull i).obj F)).obj ⟶
        TopCat.Presheaf.stalk ((oPull i).obj F).obj x :=
      TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i ((oPull i).obj F).obj x
    have hsp : sp = (stalkProdIso i hi ((oPull i).obj F) (i x)).hom ≫ Pi.π _ (⟨x, rfl⟩ : Fib i (i x)) := by
      refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
      have h1 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} i ((oPull i).obj F).obj U x hU
      have h2 := germ_stalkProdIso_π i hi ((oPull i).obj F) (i x) U hU ⟨x, rfl⟩
      exact h1.trans h2.symm
    have hU : ∀ a : Fib i (i x), a = ⟨x, rfl⟩ := fun a => Subtype.ext (hinj a.2)
    have hπ : Mono (Pi.π (fun a : Fib i (i x) => TopCat.Presheaf.stalk ((oPull i).obj F).obj a.1) ⟨x, rfl⟩) :=
      ⟨fun g h e => Pi.hom_ext _ _ fun a => by rw [hU a]; exact e⟩
    have hmono : Mono sp := by
      rw [hsp]
      exact @mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _)) _ hπ
    have hiso : IsIso (s ≫ sp) := isIso_uStalkTop i F x
    have hr : (sp ≫ inv (s ≫ sp)) ≫ s = 𝟙 _ := by
      rw [← cancel_mono sp, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp]
    exact (IsSplitEpi.mk' ⟨sp ≫ inv (s ≫ sp), hr⟩).epi
  · have : IsEmpty (Fib i y) := ⟨fun a => hy ⟨a.1, a.2⟩⟩
    exact (isZero_stalk_pushforward_of_isEmpty i hi ((oPull i).obj F) y).epi _

/-- The open–closed sequence `0 ⟶ j_! j^* F ⟶ F ⟶ i_* i^* F ⟶ 0`. -/
def closedOpenSeq (F : OSh Y) : ShortComplex (OSh Y) :=
  ShortComplex.mk (kernel.ι (cUnit i F)) (cUnit i F) (kernel.condition _)

/-- **The open–closed sequence is short exact.** -/
theorem closedOpenSeq_shortExact (hi : IsFiniteClosed i) (hinj : Function.Injective i) (F : OSh Y) :
    (closedOpenSeq i F).ShortExact := by
  have := epi_cUnit i hi hinj F
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel (closedOpenSeq i F)
    (kernelIsKernel (cUnit i F))) (inferInstance : Mono (kernel.ι (cUnit i F))) this

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
