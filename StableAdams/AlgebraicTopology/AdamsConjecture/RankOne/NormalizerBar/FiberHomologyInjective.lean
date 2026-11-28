module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarEdgeRealization
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.FullSupportSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.EdgeMonodromy
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.EdgeLoops
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.WeakEquivalenceIso
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.SectionedFiberInjective
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.NormalizedHomologyIso
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre homology of a split analytic action bar

An invariant basepoint gives an actual section. The Serre edge map then
detects the first positive fibre homology when its monodromy is trivial.
-/

open CategoryTheory Simplicial Opposite Topology HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H : Type}
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- The inclusion of the invariant object coordinate with unchanged labels. -/
def analyticActionBarSectionCoord (A : TopSimpAct X H) (v : ∀ s, X.obj s)
    (hv : ∀ {s t} (α : s ⟶ t), X.map α (v s) = v t)
    (ha : ∀ s g, (A.D.act s).act (v s) g = v s) : TopSimpCoord (trivTopAct H) A where
  Ψ :=
    { Φ := fun s =>
        { F := fun _ => v s
          L := fun _ g => g
          tgt := fun _ g => (ha s g).symm
          one := fun _ => rfl
          mul := fun _ _ _ => rfl }
      F_natural := fun α _ => hv α
      L_natural := fun _ _ _ => rfl }
  contF _ := continuous_const
  contL _ := continuous_snd

theorem analyticActionBarSectionCoord_comp (A : TopSimpAct X H) (v : ∀ s, X.obj s)
    (hv : ∀ {s t} (α : s ⟶ t), X.map α (v s) = v t)
    (ha : ∀ s g, (A.D.act s).act (v s) g = v s) :
    (analyticActionBarSectionCoord A v hv ha).topDiagHom ≫ (forgetCoord A).topDiagHom = 𝟙 _ := by
  ext s z : 2
  rfl

private theorem mono_normalized_of_homologyMap_mono (R : Type) [CommRing R] (d : ℕ)
    {K L : SSet.{0}} (f : K ⟶ L) [Mono (SSet.homologyMap f (ModuleCat.of R R) d)] :
    Mono (nH R d f) := by
  let k := StableAdams.SuspendedPowerMapDegree.normalizedCoefficientHomologyIso R K d
  let l := StableAdams.SuspendedPowerMapDegree.normalizedCoefficientHomologyIso R L d
  have h := StableAdams.SuspendedPowerMapDegree.normalizedCoefficientHomologyIso_natural R f d
  have hm : Mono (k.hom ≫ nH R d f) := h ▸
    (inferInstance : Mono (SSet.homologyMap f (ModuleCat.of R R) d ≫ l.hom))
  have h' : k.inv ≫ (k.hom ≫ nH R d f) = nH R d f := k.inv_hom_id_assoc _
  exact h' ▸ (inferInstance : Mono (k.inv ≫ (k.hom ≫ nH R d f)))

variable [SequentialSpace H] [T2Space H]

/-- The object coordinate injects in the homology of the actual analytic
action bar in its first positive degree if the group labels act trivially
in that degree and the action has a compatible fixed basepoint. -/
theorem analyticActionBar_fibIncl_homology_mono_of_section
    (R : Type) [CommRing R] (A : TopSimpAct X H) (v : ∀ s, X.obj s)
    (hv : ∀ {s t} (α : s ⟶ t), X.map α (v s) = v t)
    (hvAct : ∀ s g, (A.D.act s).act (v s) g = v s)
    [PathConnectedSpace (SSet.toTop.obj (diagSing X))]
    (d : ℕ) (hd : 1 ≤ d)
    (hF : ∀ j, 1 ≤ j → j < d → Limits.IsZero (mathlibH R (SSet.toTop.obj (diagSing X)) j))
    (ha : ∀ g : H,
      nH R d (TopCat.toSSet.map (SSet.toTop.map (diagSingMap (analyticActionBarAct A g)))) = 𝟙 _) :
    Mono (nH R d (diagSingMap (fibIncl A))) := by
  let P := diagSingMap (forgetCoord A).topDiagHom
  let p := (SSet.toTop.map P).hom
  let q := TopCat.ofHom (endpointMap p)
  let sS := diagSingMap (analyticActionBarSectionCoord A v hv hvAct).topDiagHom
  let s := SSet.toTop.map sS
  let sectionPath := s ≫ TopCat.ofHom (mappingPathConst p)
  let b := vertex (analyticBarUnitVertex H)
  have hsS : sS ≫ P = 𝟙 _ := by
    rw [← dsm_comp, analyticActionBarSectionCoord_comp]
    rfl
  have hs : sectionPath ≫ q = 𝟙 _ := by
    calc
      sectionPath ≫ q = s ≫ SSet.toTop.map P := rfl
      _ = SSet.toTop.map (sS ≫ P) := (Functor.map_comp _ _ _).symm
      _ = 𝟙 _ := (congrArg SSet.toTop.map hsS).trans (SSet.toTop.map_id _)
  let : Fibration (TopCat.toSSet.map q) := isKanFibration_toSSet_map q (isSerreFibration_endpointMap p)
  let : PathConnectedSpace (SSet.toTop.obj (diagSing (topDiag (trivTopAct H)))) :=
    StableAdams.ArithmeticFractureSquare.BKCompleteness.pathConnectedSpace_realization (analyticBarUnitVertex H) (by
      constructor
      intro a c
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
      exact congrArg SSet.π₀.mk ((analyticBarZero_subsingleton H).elim a c))
  let i : SSet.toTop.obj (diagSing X) ⟶ fiberTop q b :=
    TopCat.ofHom (analyticActionBarFibreInclusion A)
  have hi : IsCubicalWeakEquivalence i.hom := analyticActionBarFibreInclusion_weak A
  let : PathConnectedSpace (fiberTop q b) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (SSet.toTop.obj (diagSing X)))
    refine ⟨⟨i x⟩, fun a c => ?_⟩
    obtain ⟨xa, ha⟩ := hi.1 a
    obtain ⟨xc, hc⟩ := hi.1 c
    exact ha.symm.trans (((PathConnectedSpace.joined xa xc).map i.hom.continuous).trans hc)
  have hLower (j : ℕ) (hj : 1 ≤ j) (hjd : j < d) : Limits.IsZero (mathlibH R (fiberTop q b) j) := by
    let e := weakSingularHomologyIso R j i hi
    let left := TopCat.toSSet.obj (SSet.toTop.obj (diagSing X))
    let right := TopCat.toSSet.obj (fiberTop q b)
    let norm (K : SSet.{0}) := StableAdams.SuspendedPowerMapDegree.normalizedCoefficientHomologyIso R K j
    exact (hF j hj hjd).of_iso (((norm left).trans (e.trans (norm right).symm)).symm)
  let c := TopCat.toSSet.map (fiberTopι q b)
  have hc : Mono (SSet.homologyMap c (ModuleCat.of R R) d) := (ModuleCat.mono_iff_injective _).2
    (injective_fibreIncl_homology_of_section_of_monodromy R q b sectionPath hs d hd
      (analyticActionBar_monodromy_id_of_label R d A ha) hLower)
  have hc' : Mono (nH R d c) := mono_normalized_of_homologyMap_mono R d c
  let r := TopCat.ofHom (mappingPathPr p)
  let ei := weakSingularHomologyIso R d i hi
  let er := weakSingularHomologyIso R d r (isCubicalWeakEquivalence_mappingPathPr p)
  let f := diagSingMap (fibIncl A)
  have hrep : SSet.toTop.map f = i ≫ fiberTopι q b ≫ r := rfl
  have hm : Mono (nH R d (TopCat.toSSet.map (SSet.toTop.map f))) := by
    rw [hrep, Functor.map_comp, Functor.map_comp, nH_comp, nH_comp]
    change Mono (ei.hom ≫ nH R d c ≫ er.hom)
    infer_instance
  let u := sSetTopAdj.unit.app (diagSing X)
  let w := sSetTopAdj.unit.app (diagSing (topDiag A))
  let eu := weakNormalizedHomologyIso R d u (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit _)
  have h : nH R d f ≫ nH R d w =
      eu.hom ≫ nH R d (TopCat.toSSet.map (SSet.toTop.map f)) := by
    rw [← nH_comp, weakNormalizedHomologyIso_hom, ← nH_comp]
    exact congrArg (nH R d) (sSetTopAdj.unit.naturality f)
  have : Mono (nH R d f ≫ nH R d w) := h.symm ▸ inferInstance
  exact mono_of_mono (nH R d f) (nH R d w)

end StableAdams.RankOneFiberDegree
