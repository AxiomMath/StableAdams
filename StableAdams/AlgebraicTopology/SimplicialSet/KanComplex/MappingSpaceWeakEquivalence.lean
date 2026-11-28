module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.Lift
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.KanQuillen
import StableAdams.AlgebraicTopology.Completion.ModPHomotopyInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping spaces preserve weak equivalences between Kan complexes

* `ihom_rlp_I`: `Map(B, -)` preserves trivial fibrations, for every simplicial set `B`
  (the adjoint lifting problem is against `B ◁ (∂Δ[n] ↪ Δ[n])`, a monomorphism).
* **`ihom_isWeakEquivalence`**: for Kan complexes `X`, `Y` and a weak equivalence `f : X ⟶ Y`,
  `Map(B, f)` is a weak equivalence, by K. S. Brown's factorization through the mapping path space
  (`HoLim.mps`, `HoLim.mpr`) and the Kan–Quillen inputs `HoLim.kqInputs`.
* Consequences for the mapping-space zigzag of `analytic-etale-comparison` with
  `C = completionFunctor₀ p`: `β̃ = Map(ét_p(Spec ℂ), β)` is a weak equivalence, and so is
  `α̃ = Map(ét_p(Spec ℂ), α)` under the premises of the completed `α`.
-/

noncomputable section

universe w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open MonoidalClosed SSet StableAdams.GammaSpaceHomotopyTheory

open SSet.modelCategoryQuillen (I)

namespace StableAdams.EtaleHomotopyType

namespace EtaLift

/-- **`Map(B, -)` preserves trivial fibrations.** -/
theorem ihom_rlp_I (B : SSet.{w}) {X Y : SSet.{w}} (p : X ⟶ Y) (hp : I.rlp p) :
    I.rlp ((ihom B).map p) := by
  intro _ _ g hg
  obtain ⟨n⟩ := hg
  rw [← Adjunction.hasLiftingProperty_iff (ihom.adjunction B)]
  rw [← rlp_monomorphisms] at hp
  have : Mono ((tensorLeft B).map (boundary.{w} n).ι) := (tensorLeft B).map_mono _
  exact hp _ (MorphismProperty.monomorphisms.infer_property _)

/-- **`Map(B, -)` preserves weak equivalences between Kan complexes.** -/
theorem ihom_isWeakEquivalence (B : SSet.{w}) {X Y : SSet.{w}} [hX : KanComplex X] [hY : KanComplex Y]
    (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) : SSetW.IsWeakEquivalence ((ihom B).map f) := by
  let F : Discrete PUnit.{1} ⥤ SSet.{w} := (Functor.const _).obj X
  let G : Discrete PUnit.{1} ⥤ SSet.{w} := (Functor.const _).obj Y
  let ff : F ⟶ G := (Functor.const _).map f
  have : ∀ a, KanComplex (F.obj a) := fun _ => hX
  have : ∀ a, KanComplex (G.obj a) := fun _ => hY
  let a : Discrete PUnit.{1} := ⟨⟨⟩⟩
  have hsq : (HoLim.mps ff).app a ≫ (HoLim.mpq ff).app a = 𝟙 _ := by
    rw [← NatTrans.comp_app, HoLim.mps_mpq]; rfl
  have hsr : (HoLim.mps ff).app a ≫ (HoLim.mpr ff).app a = f := by
    rw [← NatTrans.comp_app, HoLim.mps_mpr]; rfl
  have hqI := HoLim.rlp_I_mpq ff a
  have hrJ := HoLim.rlp_J_mpr ff a
  have hq : SSetW.IsWeakEquivalence ((HoLim.mpq ff).app a) :=
    HoLim.kqInputs.{w}.rlp_I_le_weakEquivalences _ hqI
  have hs : SSetW.IsWeakEquivalence ((HoLim.mps ff).app a) :=
    SSetW.IsWeakEquivalence.of_comp_left hq (by rw [hsq]; exact SSetW.isWeakEquivalence_id _)
  have hr : SSetW.IsWeakEquivalence ((HoLim.mpr ff).app a) :=
    SSetW.IsWeakEquivalence.of_comp_right hs (by rw [hsr]; exact hf)
  have hrI := HoLim.kqInputs.{w}.trivialFibration_of_fibration _ hrJ hr
  have hQ : SSetW.IsWeakEquivalence ((ihom B).map ((HoLim.mpq ff).app a)) :=
    HoLim.kqInputs.{w}.rlp_I_le_weakEquivalences _ (ihom_rlp_I B _ hqI)
  have hR : SSetW.IsWeakEquivalence ((ihom B).map ((HoLim.mpr ff).app a)) :=
    HoLim.kqInputs.{w}.rlp_I_le_weakEquivalences _ (ihom_rlp_I B _ hrI)
  have hS : SSetW.IsWeakEquivalence ((ihom B).map ((HoLim.mps ff).app a)) := by
    refine SSetW.IsWeakEquivalence.of_comp_left hQ ?_
    rw [← CategoryTheory.Functor.map_comp, hsq, CategoryTheory.Functor.map_id]
    exact SSetW.isWeakEquivalence_id _
  rw [← hsr, CategoryTheory.Functor.map_comp]
  exact hS.comp hR

section completion

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient HoLim StableAdams.AlgebraicPermutativeCategories

variable (Xo : SimplicialObject (Over SpecC)) (p : ℕ) [Fact p.Prime]

instance kan_setC : KanComplex (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.setC ℂ (completionFunctor₀ p) Xo) :=
  holim_kanComplex (hF := fun _ => completion₀_kanComplex p _) _

instance kan_etC : KanComplex (etC ℂ (completionFunctor₀ p) (Xo ⋙ Over.forget SpecC)) :=
  holim_kanComplex (hF := fun _ => completion₀_kanComplex p _) _

/-- **`α̃ = Map(ét_p(Spec ℂ), α)` is a weak equivalence** whenever `α` is. -/
theorem alphaTilde_completion_isWeak
    (h : SSetW.IsWeakEquivalence (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) Xo)) :
    SSetW.IsWeakEquivalence (alphaTilde Xo (completionFunctor₀ p)) :=
  ihom_isWeakEquivalence _ _ h

end completion

end EtaLift

end StableAdams.EtaleHomotopyType
