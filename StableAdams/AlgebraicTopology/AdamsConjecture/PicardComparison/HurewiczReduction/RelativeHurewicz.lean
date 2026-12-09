module

public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Section
public import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivity
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiber
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointConjugacy
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion
open StableAdams.EtaleHomotopyType.CoskTest StableAdams.ConnectiveComplexKTheory.Connectivity

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

/-- Transfer a relative Hurewicz calculation through an exact square with
weak replacement maps from the endpoints of the original simplicial map. -/
theorem homology_iso_of_kan_conn_square {X Y K L : SSet.{1}}
    [SSet.KanComplex K] [SSet.KanComplex L] (f : X ⟶ Y) (fKan : K ⟶ L)
    (jX : X ⟶ K) (jY : Y ⟶ L) (weakX : SSetW.IsWeakEquivalence jX)
    (weakY : SSetW.IsWeakEquivalence jY) (commute : f ≫ jY = jX ≫ fKan)
    (n q : ℕ) (hq : q < n) (connected : Conn fKan n) :
    IsIso (SSet.homologyMap f liftedIntegerCoefficient q) := by
  let H : SSet.{1} ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
    SSet.homologyFunctor liftedIntegerCoefficient q
  have : IsIso (H.map jX) :=
    isIso_homologyMap_of_weak (ULift.{1} ℤ) jX weakX q
  have : IsIso (H.map jY) :=
    isIso_homologyMap_of_weak (ULift.{1} ℤ) jY weakY q
  have : IsIso (H.map fKan) :=
    (homConn_of_conn liftedIntegerCoefficient fKan n connected).1 q hq
  have square : H.map f ≫ H.map jY = H.map jX ≫ H.map fKan := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map commute
  have eq : H.map f = (H.map jX ≫ H.map fKan) ≫ inv (H.map jY) := by
    rw [← square, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change IsIso (H.map f)
  rw [eq]
  infer_instance

/-- With connected source and target, one source vertex supplies the based
homotopy hypotheses for relative Hurewicz. -/
theorem conn_of_connected_based_range {K L : SSet.{1}}
    [SSet.KanComplex K] [SSet.KanComplex L] [Subsingleton K.π₀] [Subsingleton L.π₀]
    (f : K ⟶ L) (q : ℕ) (v : K _⦋0⦌)
    (lower : ∀ i < q, Function.Bijective
      (KanCx.mapπ (n := i+1) f (rfl : f.app _ v = _)))
    (top : Function.Surjective (KanCx.mapπ (n := q+1) f (rfl : f.app _ v = _))) :
    Conn f (q+1) := by
  refine ⟨fun y => ⟨SSet.π₀.mk v, Subsingleton.elim _ _⟩,
    fun _ _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
  · intro i w hi
    have hvw : SSet.π₀.mk v = SSet.π₀.mk w := Subsingleton.elim _ _
    have h := lower i (Nat.lt_of_succ_lt_succ hi)
    exact ⟨injective_mapπ_of_π₀ f (i+1) hvw h.1,
      surjective_mapπ_of_π₀ f (i+1) hvw h.2⟩
  · intro i w hi
    have hvw : SSet.π₀.mk v = SSet.π₀.mk w := Subsingleton.elim _ _
    have equal : i = q := Nat.succ.inj hi
    subst i
    exact surjective_mapπ_of_π₀ f (q+1) hvw top

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

/-- The actual grade map after functorial simplicial fibrant replacement. -/
abbrev originalMayGradeKanMap :=
  fibR.map (originalMayStrictEvenUnaryFiberMap p k)

end StableAdams.EvenPicardSpectrum.MayRectification
