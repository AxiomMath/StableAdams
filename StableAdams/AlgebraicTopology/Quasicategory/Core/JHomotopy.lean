module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Components
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.AlgebraicTopology.Quasicategory.Core.PrismVerticalEdge
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedReplete
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

/-- The literal interval restriction of an ambient walking-isomorphism homotopy
between core-valued maps factors through the maximal core. -/
theorem corePrism_of_ambientJHomotopy {K E : SSet.{u}} [E.Quasicategory]
    {f g : K ⟶ (core E : SSet.{u})}
    (H : JHomotopy (f ≫ (core E).ι) (g ≫ (core E).ι)) :
    ∃ P : K ⊗ Δ[1] ⟶ (core E : SSet.{u}), ι₀ ≫ P = f ∧ ι₁ ≫ P = g ∧
      P ≫ (core E).ι = (K ◁ Core.ΔJ) ≫ H.H := by
  let j : (Δ[1] : SSet.{u}) ⟶ J.{u} := Core.ΔJ
  let P := (K ◁ j) ≫ H.H
  have h₀ : ι₀ ≫ P = f ≫ (core E).ι := by
    dsimp only [P, j]
    rw [← Category.assoc]
    refine Eq.trans ?_ H.h₀
    congr 1
  have h₁ : ι₁ ≫ P = g ≫ (core E).ι := by
    dsimp only [P, j]
    rw [← Category.assoc]
    refine Eq.trans ?_ H.h₁
    congr 1
  have vertical (a : K _⦋0⦌) : IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge P a)) := by
    let s := j.app (op ⦋1⦌) DerPB.ι1
    let F := lift (SSet.const a : J.{u} ⟶ K) (𝟙 J.{u}) ≫ H.H
    exact (isEquivEdge_congr ((SSet.Edge.mk' s).map F)
      (SSet.Edge.mk' (prismVerticalEdge P a)) rfl).mp
      (isEquivEdge_map F (CET.isEquivEdge_J s))
  have tracks (a : K _⦋0⦌) : ∃ b : K _⦋0⦌, SSet.π₀.mk a = SSet.π₀.mk b ∧
      IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge P b)) :=
    ⟨a, rfl, vertical a⟩
  obtain ⟨hP₀, hP₁⟩ := corePrism_endpoints P h₀ h₁ tracks
  exact ⟨corePrism P h₀ h₁ tracks, hP₀, hP₁, rfl⟩

/-- A walking-isomorphism homotopy between core-valued endpoints gives a
simplicial homotopy in the core, for an arbitrary simplicial source. -/
theorem simpHomotopic_core_of_ambientJHomotopy {K E : SSet.{u}} [E.Quasicategory]
    {f g : K ⟶ (core E : SSet.{u})}
    (H : JHomotopy (f ≫ (core E).ι) (g ≫ (core E).ι)) :
    StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic f g := by
  obtain ⟨P,h₀,h₁,-⟩ := corePrism_of_ambientJHomotopy H
  exact StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic.of_homotopy
    { h := P, h₀ := h₀, h₁ := h₁, rel := bot_tensor_ext _ _ }

/-- If one endpoint lands in the core, an ambient walking-isomorphism
homotopy also supplies the other core factor. -/
theorem exists_core_simpHomotopic_of_ambientJHomotopy {K E : SSet.{u}} [E.Quasicategory]
    (f : K ⟶ (core E : SSet.{u})) (g : K ⟶ E)
    (H : JHomotopy (f ≫ (core E).ι) g) :
    ∃ gc : K ⟶ (core E : SSet.{u}), gc ≫ (core E).ι = g ∧
      StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic f gc := by
  obtain ⟨e, he⟩ := CTest.eqRel_of_jHomotopy H
  let W : Set (K _⦋1⦌) := Set.univ
  have invariant := replete K W E e.edge
    ((isEquivEdge_congr e (SSet.Edge.mk' e.edge) rfl).1 he)
  rw [e.src_eq, e.tgt_eq] at invariant
  have source : IsMarked K W E (CTest.toV (f ≫ (core E).ι)) := by
    intro w _
    let : SSet.KanComplex (core E : SSet.{u}) := core_kanComplex
    exact isEquivEdge_of_kan (core E).ι (f.app (op ⦋1⦌) w)
  let gc : K ⟶ (core E : SSet.{u}) :=
    DerPB.toCore g (fun w => invariant.mp source w (Set.mem_univ _))
  exact ⟨gc, rfl, simpHomotopic_core_of_ambientJHomotopy H⟩

end StableAdams.EvenPicardSpectrum.MayRectification
