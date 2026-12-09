module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.HornBaseChange
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.StdSimplex
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplex criterion for sharp maps

A simplicial map `p : X ⟶ B` is sharp
(`StrictSequentialSpectrumModel.IsSharp`) if and only if for every simplex `b : Δ[n] ⟶ B` and every ordinal map
`α : [m] ⟶ [n]`, the actual map `X ×_B Δ[m] ⟶ X ×_B Δ[n]` induced by `α` is weak
(`simplicial_sharp_simplex_criterion`); all simplex occurrences (including degenerate or repeated
ones) and all dimensions are quantified.

Proof: maps between standard simplices are weak
(`PuncturedCellRetraction.isWeakEquivalence_stdSimplex_map`), giving one direction. Conversely, horn inclusions have
weak base changes (`Wk_horn`, by gluing facets); the class `Qm p` of monomorphisms whose base
changes are weak is closed under coproducts, cobase change, sequential composition and retracts
(`TwoSidedGrothendieckInvariance.SharpCore`), so it contains every anodyne extension, which by the small object argument
at `ℵ₀` is a retract of a sequential composite of pushouts of coproducts of horn inclusions. A weak
map over `B` factors as a trivial cofibration (anodyne) followed by a trivial fibration, whose base
change is again a trivial fibration.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore

open SSet.modelCategoryQuillen

variable {X B : SSet.{u}} {p : X ⟶ B}

/-- **Horn inclusions**: the base change of `Λ[n+1, i] ⊆ Δ[n+1]` over `B` is weak. -/
theorem Wk_horn (H : SimplexTest p) {n : ℕ} (b : (Δ[n + 1] : SSet.{u}) ⟶ B) (i : Fin (n + 2)) :
    Wk p (jS b (SSet.horn.{u} (n + 1) i)) := by
  let 𝒯 : Finset (Finset (Fin (n + 2))) :=
    (Finset.univ.erase i).image (fun j => ({j}ᶜ : Finset (Fin (n + 2))))
  have hhorn : unionF.{u} 𝒯 = SSet.horn.{u} (n + 1) i := by
    apply le_antisymm
    · refine Finset.sup_le fun T hT => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hT
      rw [SSet.horn_eq_iSup]
      exact le_iSup (fun j : ({i}ᶜ : Set (Fin (n + 2))) => SSet.stdSimplex.face {j.1}ᶜ)
        ⟨j, (Finset.mem_erase.1 hj).1⟩
    · rw [SSet.horn_eq_iSup]
      refine iSup_le fun j => Finset.le_sup (f := SSet.stdSimplex.face) ?_
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)
  have hne : 𝒯.Nonempty := by
    refine Finset.Nonempty.image ?_ _
    refine Finset.card_pos.1 ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hk : ∀ T ∈ 𝒯, i ∈ T := by
    intro T hT
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hT
    simpa [eq_comm] using (Finset.mem_erase.1 hj).1
  have hkU := face_le_unionF.{u} hne hk
  have w1 : Wk p (jST b hkU) := Wk_unionF b H i 𝒯.card 𝒯 le_rfl hne hk hkU
  have w2 : Wk p (jST b (hhorn ▸ hkU)) := Wk_congr p b hhorn hkU _ w1
  have w0 := Wk_jS_face b H {i} (Finset.singleton_nonempty i)
  rw [← jST_jS b (hhorn ▸ hkU)] at w0
  change SSetW.IsWeakEquivalence ((PB p).map (_ ≫ _)) at w0
  rw [Functor.map_comp] at w0
  exact SSetW.IsWeakEquivalence.of_comp_right w2 w0

/-- **The generating trivial cofibrations lie in `Qm p`.** -/
theorem J_le_Qm (H : SimplexTest p) : J.{u} ≤ Qm p := by
  intro K L f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun a₀ a w => ?_, MorphismProperty.monomorphisms.infer_property _⟩
  subst w
  exact Wk_horn H a i

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance isSmall_J : MorphismProperty.IsSmall.{u} J.{u} := by
  dsimp only [J]
  exact MorphismProperty.isSmall_iSup _

instance isCardinalForSmallObjectArgument_J :
    MorphismProperty.IsCardinalForSmallObjectArgument J.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      simp only [J, MorphismProperty.iSup_iff] at hi
      obtain ⟨n, ⟨i⟩⟩ := hi
      infer_instance
    infer_instance

/-- **Anodyne extensions lie in `Qm p`.** -/
theorem anodyne_le_Qm (H : SimplexTest p) : SSet.anodyneExtensions.{u} ≤ Qm p := by
  rw [SSet.anodyneExtensions_eq_llp_rlp,
    SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0]
  refine (MorphismProperty.retracts_monotone ?_).trans (MorphismProperty.retracts_le _)
  exact (MorphismProperty.transfiniteCompositionsOfShape_monotone ℕ
    ((MorphismProperty.pushouts_monotone (MorphismProperty.coproducts_le_iff.2 (J_le_Qm H))).trans
      (MorphismProperty.pushouts_le (P := Qm p)))).trans
    (MorphismProperty.transfiniteCompositionsOfShape_le _ ℕ)

/-- `sharpMap` is conjugate to the base change `PB p`. -/
lemma sharpMap_conj {A A' : SSet.{u}} (a : A ⟶ B) (a' : A' ⟶ B) (u : A ⟶ A') (hu : u ≫ a' = a) :
    StrictSequentialSpectrumModel.sharpMap p a a' u hu ≫ (pullbackSymmetry p a').hom =
      (pullbackSymmetry p a).hom ≫
        (PB p).map (Over.homMk u hu : CategoryTheory.Over.mk a ⟶ CategoryTheory.Over.mk a') := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, StrictSequentialSpectrumModel.sharpMap_snd]
    change _ = _ ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
    erw [pullback.lift_fst, pullbackSymmetry_hom_comp_fst_assoc]
    rfl
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, StrictSequentialSpectrumModel.sharpMap_fst]
    change _ = _ ≫ pullback.lift _ _ _ ≫ pullback.snd _ _
    erw [pullback.lift_snd, pullbackSymmetry_hom_comp_snd]

lemma weak_sharpMap_iff {A A' : SSet.{u}} (a : A ⟶ B) (a' : A' ⟶ B) (u : A ⟶ A')
    (hu : u ≫ a' = a) : SSetW.IsWeakEquivalence (StrictSequentialSpectrumModel.sharpMap p a a' u hu) ↔
      SSetW.IsWeakEquivalence
        ((PB p).map (Over.homMk u hu : CategoryTheory.Over.mk a ⟶ CategoryTheory.Over.mk a')) :=
  ⟨fun h => FixedObj.weak_of_conj (pullbackSymmetry p a).symm (pullbackSymmetry p a').symm
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← sharpMap_conj,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]) h,
    fun h => FixedObj.weak_of_conj (pullbackSymmetry p a) (pullbackSymmetry p a')
      (sharpMap_conj a a' u hu) h⟩

/-- Trivial fibrations lie in `Qf p`: their base changes are trivial fibrations. -/
lemma Qf_of_rlp_I {M A' : SSet.{u}} (t : M ⟶ A') (ht : I.rlp t) : Qf p t := by
  intro a₀ a' w
  subst w
  have outer : IsPullback (pullback.snd (t ≫ a') p) (pullback.fst (t ≫ a') p) p (t ≫ a') :=
    (IsPullback.of_hasPullback (t ≫ a') p).flip
  have hsq : IsPullback ((PB p).map (Over.homMk t rfl : Over.mk (t ≫ a') ⟶ Over.mk a'))
      (pullback.fst (t ≫ a') p) (pullback.fst a' p) t := by
    have outer' : IsPullback ((PB p).map (Over.homMk t rfl : Over.mk (t ≫ a') ⟶ Over.mk a') ≫
        pullback.snd a' p) (pullback.fst (t ≫ a') p) p (t ≫ a') := by
      convert outer using 1 <;> first | rfl | exact pullback.lift_snd (f := a') (g := p) _ _ _
    have hcomm : (PB p).map (Over.homMk t rfl : Over.mk (t ≫ a') ⟶ Over.mk a') ≫
        pullback.fst a' p = pullback.fst (t ≫ a') p ≫ t :=
      pullback.lift_fst (f := a') (g := p) _ _ _
    exact IsPullback.of_right outer' hcomm (IsPullback.of_hasPullback a' p).flip
  exact KanQuillen.isWeakEquivalence_of_rlp_I _
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip ht)

attribute [local instance] KanQuillen.modelCategory in
/-- **The simplex criterion for sharp maps.** -/
theorem simplicial_sharp_simplex_criterion (p : X ⟶ B) :
    StrictSequentialSpectrumModel.IsSharp p ↔ ∀ ⦃n m : SimplexCategory⦄ (b : SSet.stdSimplex.obj n ⟶ B) (α : m ⟶ n),
      weakEquivalences SSet.{u}
        (StrictSequentialSpectrumModel.sharpMap p (SSet.stdSimplex.map α ≫ b) b (SSet.stdSimplex.map α) rfl) := by
  constructor
  · intro hp n m b α
    exact hp _ _ _ rfl (PuncturedCellRetraction.isWeakEquivalence_stdSimplex_map α)
  · intro H A A' a a' u hu hw
    have HT : SimplexTest p := fun n m b α => (weak_sharpMap_iff _ _ _ rfl).1 (H b α)
    refine (weak_sharpMap_iff a a' u hu).2 ?_
    let F := MorphismProperty.factorizationData (MorphismProperty.monomorphisms SSet.{u}) I.{u}.rlp u
    have ht : SSetW.IsWeakEquivalence F.p := KanQuillen.isWeakEquivalence_of_rlp_I _ F.hp
    have hi : SSetW.IsWeakEquivalence F.i :=
      SSetW.IsWeakEquivalence.of_comp_left ht (by rw [F.fac]; exact hw)
    have hai : SSet.anodyneExtensions F.i := by
      have : trivialCofibrations SSet.{u} F.i := ⟨F.hi, hi⟩
      rw [← fibrations_llp] at this
      exact this
    have hq := (anodyne_le_Qm HT _ hai).1
    have e : (Over.homMk u hu : Over.mk a ⟶ Over.mk a') =
        (Over.homMk F.i (by change F.i ≫ F.p ≫ a' = a; rw [← Category.assoc, F.fac, hu]) :
          Over.mk a ⟶ Over.mk (F.p ≫ a')) ≫ (Over.homMk F.p : Over.mk (F.p ≫ a') ⟶ Over.mk a') :=
      Over.OverMorphism.ext F.fac.symm
    rw [e, Functor.map_comp]
    exact (hq _ _ _).comp (Qf_of_rlp_I F.p F.hp _ _ _)

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore
