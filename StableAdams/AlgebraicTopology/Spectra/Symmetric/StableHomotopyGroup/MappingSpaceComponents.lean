module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.DerivedFreeAdjunction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.CofibrantSource
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps in the stable homotopy category are components of mapping spaces

For a projectively cofibrant `A` and a `J`-fibrant `Z`, with vertices of `Map(A, Z)` read as maps
`rep : A ⊗ S⁰ ⟶ Z`:

* `LS_endpt_eq`: the two endpoint inclusions `A ⊗ e₀, A ⊗ e₁ : A ⊗ S⁰ ⟶ A ⊗ I₊` agree in the stable homotopy
  category (both are sections of the stable equivalence `A ⊗ collapse`);
* **`LS_rep_eq_iff`**: `LS (rep x₀) = LS (rep x₁)` iff `x₀` and `x₁` lie in one component of `Map(A, Z)`;
  the converse direction realizes a right homotopy through a very good path object `Q` and compares the two
  endpoint evaluations on `π₀ Map(A, -)` through `Map(A, ι)`, which is bijective on components (`ι` is a
  level equivalence between `J`-fibrant spectra, `levelW_of_WOmega_of_rlp_terminal`, `weak_mapObj_of_levelW`);
* **`hoMapEquiv`**: `π₀ Map(A, Z) ≃ (LS (A ⊗ S⁰) ⟶ LS Z)`, `π₀.mk x ↦ LS (rep x)` (`hoMapEquiv_mk`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MorphismProperty HomotopicalAlgebra

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

attribute [local instance] stableModelStructure

/-- The two endpoints agree in the stable homotopy category. -/
theorem LS_endpt_eq (A : SymmetricSpectrum) :
    LS.map ((TK.obj A).map (endpt 0)) = LS.map ((TK.obj A).map (endpt 1)) := by
  have hc : ∀ i : Fin 2, (TK.obj A).map (endpt i) ≫ (TK.obj A).map collapse = 𝟙 _ := fun i => by
    rw [← Functor.map_comp, endpt_collapse, CategoryTheory.Functor.map_id]
  have hw : WOmega ((TK.obj A).map collapse) := by
    have h0 : WOmega ((TK.obj A).map (endpt 0)) := WOmega_of_levelW (levelW_TK_endpt A 0)
    exact WOmega.of_precomp _ _ h0 (by rw [hc 0]; exact WOmega.id_mem _)
  have : IsIso (LS.map ((TK.obj A).map collapse)) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ hw
  have e : ∀ i : Fin 2, LS.map ((TK.obj A).map (endpt i)) = inv (LS.map ((TK.obj A).map collapse)) := fun i => by
    rw [← Category.comp_id (LS.map ((TK.obj A).map (endpt i))), ← IsIso.hom_inv_id (LS.map ((TK.obj A).map collapse)),
      ← Category.assoc, ← Functor.map_comp, hc i, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [e 0, e 1]

/-- Along an edge of `Map(A, Z)` the represented maps agree in the stable homotopy category. -/
theorem LS_rep_of_edge (A Z : SymmetricSpectrum) {x₀ x₁ : ((MapG.obj (op A)).obj Z).right _⦋0⦌}
    (e : SSet.Edge x₀ x₁) : LS.map (rep A Z x₀) = LS.map (rep A Z x₁) := by
  let H := ((mapAdj₂.adj A).homEquiv _ _).symm (edgeMap e.edge)
  have hH : ∀ i : Fin 2, (TK.obj A).map (endpt i) ≫ H =
      rep A Z (((MapG.obj (op A)).obj Z).right.δ (1 - i) e.edge) := fun i => by
    rw [rep, ← endpt_edgeMap, Adjunction.homEquiv_naturality_left_symm]
  have h0 := hH 0
  have h1 := hH 1
  rw [show (1 : Fin 2) - 0 = 1 from rfl, e.src_eq] at h0
  rw [show (1 : Fin 2) - 1 = 0 from rfl, e.tgt_eq] at h1
  rw [← h0, ← h1, Functor.map_comp, Functor.map_comp, LS_endpt_eq]

theorem LS_rep_of_eqvGen (A Z : SymmetricSpectrum) {x₀ x₁ : ((MapG.obj (op A)).obj Z).right _⦋0⦌}
    (h : Relation.EqvGen SSet.π₀Rel x₀ x₁) : LS.map (rep A Z x₀) = LS.map (rep A Z x₁) := by
  induction h with
  | rel _ _ hr => exact LS_rep_of_edge A Z hr.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The tensor with `S⁰` of a cofibrant spectrum is cofibrant. -/
theorem isCofibrant_TK_unit {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A)) :
    IsCofibrant ((TK.obj A).obj (𝟙_ PointedSSet.{0})) := by
  have h : genI.rlp.llp (initial.to A ≫ (eUnit A).inv) :=
    genI.rlp.llp.comp_mem _ _ hA (MorphismProperty.of_isIso _ _)
  rw [show initial.to A ≫ (eUnit A).inv = initial.to _ from initial.hom_ext _ _] at h
  exact (isCofibrant_iff _).2 ((cofibration_iff _).2 h)

/-- **Equal stable classes are one component.** -/
theorem LS_rep_eq_iff {A Z : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A)) (hZ : J.rlp (terminal.from Z))
    (x₀ x₁ : ((MapG.obj (op A)).obj Z).right _⦋0⦌) :
    LS.map (rep A Z x₀) = LS.map (rep A Z x₁) ↔ SSet.π₀.mk x₀ = SSet.π₀.mk x₁ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : IsCofibrant ((TK.obj A).obj (𝟙_ PointedSSet.{0})) := isCofibrant_TK_unit hA
    have : IsFibrant Z := (isFibrant_iff Z).2 ((fibration_iff _).2 hZ)
    have hR : RightHomotopyRel (rep A Z x₀) (rep A Z x₁) := (RightHomotopyRel.iff_map_eq LS _ _).2 h
    obtain ⟨Q, _⟩ := PathObject.exists_very_good Z
    let hh := hR.rightHomotopy Q
    let M : SymmetricSpectrum ⥤ PointedSSet.{0} := MapG.obj (op A)
    let v := vtxOf A Q.P hh.h
    have hv : rep A Q.P v = hh.h := rep_vtxOf _ _ _
    have hp : ∀ (p : Q.P ⟶ Z) (x : ((MapG.obj (op A)).obj Z).right _⦋0⦌), hh.h ≫ p = rep A Z x →
        (M.map p).right.app _ v = x := fun p x hx =>
      rep_injective A Z (by rw [rep_post, hv, hx])
    have e0 := hp Q.p₀ x₀ hh.h₀
    have e1 := hp Q.p₁ x₁ hh.h₁
    have hQ : J.rlp (terminal.from Q.P) := (fibration_iff _).1 ((isFibrant_iff Q.P).1 inferInstance)
    have hι : levelW Q.ι := levelW_of_WOmega_of_rlp_terminal Q.ι
      ((weakEquivalence_iff Q.ι).1 inferInstance) hZ hQ
    have hb := StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.bijective_mapπ₀
      (weak_mapObj_of_levelW hA Q.ι ((rlp_genJ_terminal_iff_omega Z).1 hZ).1
        ((rlp_genJ_terminal_iff_omega Q.P).1 hQ).1 hι)
    have key : ∀ (p : Q.P ⟶ Z), Q.ι ≫ p = 𝟙 Z → ∀ y,
        SSet.mapπ₀ (M.map p).right (SSet.mapπ₀ (M.map Q.ι).right y) = y := fun p hp y => by
      obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective y
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      congr 1
      change ((M.map Q.ι ≫ M.map p).right).app _ z = z
      rw [← Functor.map_comp, hp, CategoryTheory.Functor.map_id]
      rfl
    obtain ⟨w, hw⟩ := hb.2 (SSet.π₀.mk v)
    have k0 := key Q.p₀ Q.ι_p₀ w
    have k1 := key Q.p₁ Q.ι_p₁ w
    rw [hw, SSet.mapπ₀_mk, e0] at k0
    rw [hw, SSet.mapπ₀_mk, e1] at k1
    rw [k0, k1]
  · exact LS_rep_of_eqvGen A Z ((SSet.π₀.mk_eq_mk_iff _ _).1 h)

/-- **Maps in the stable homotopy category are components of the mapping space.** -/
def hoMapEquiv {A Z : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A)) (hZ : J.rlp (terminal.from Z)) :
    SSet.π₀ ((MapG.obj (op A)).obj Z).right ≃ (LS.obj ((TK.obj A).obj (𝟙_ PointedSSet.{0})) ⟶ LS.obj Z) :=
  Equiv.ofBijective (SSet.π₀.lift (fun x => LS.map (rep A Z x)) fun _ _ e => LS_rep_of_edge A Z e) (by
    constructor
    · intro y₀ y₁ h
      obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective y₀
      obtain ⟨x₁, rfl⟩ := SSet.π₀.mk_surjective y₁
      rw [SSet.π₀.lift_mk, SSet.π₀.lift_mk] at h
      exact (LS_rep_eq_iff hA hZ x₀ x₁).1 h
    · intro φ
      have : IsCofibrant ((TK.obj A).obj (𝟙_ PointedSSet.{0})) := isCofibrant_TK_unit hA
      have : IsFibrant Z := (isFibrant_iff Z).2 ((fibration_iff _).2 hZ)
      obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization LS _ Z φ
      exact ⟨SSet.π₀.mk (vtxOf A Z f), by rw [SSet.π₀.lift_mk, rep_vtxOf]⟩)

theorem hoMapEquiv_mk {A Z : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A)) (hZ : J.rlp (terminal.from Z))
    (x : ((MapG.obj (op A)).obj Z).right _⦋0⦌) :
    hoMapEquiv hA hZ (SSet.π₀.mk x) = LS.map (rep A Z x) := rfl

end StableAdams.ConnectiveComplexKTheory.ModStab
