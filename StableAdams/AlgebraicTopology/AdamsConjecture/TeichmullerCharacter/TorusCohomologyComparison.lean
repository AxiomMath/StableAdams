module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.BundleBarComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.RadialComparisonBar
public import Mathlib.GroupTheory.Nilpotent
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Defs
public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.BundleBarZigzag
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiber
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.ClassifyingZigzag
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellEquivariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.FiberHomology
public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.TorusHomotopyOrbits
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Teichmüller character on singular bars in rank one

For distinct primes `p ≠ q` and the chosen Teichmüller embedding `E`:

* `isHomologyEquiv_fθ`: the analytic classifying map `f = B^M θ_T : B^M G → B_T` is a mod-`p`
  homology isomorphism;
* `fθ_iff_barMap`: for a character `θ` of a discrete group and a field `k`, `B^M θ` is a
  `k`-homology equivalence iff the realized singular bar map `|B_sing θ|` is;
* `homologyMap_iso_of_toTop`: a map of simplicial sets whose realization is a homology
  equivalence induces isomorphisms on simplicial homology;
* **`isIso_homologyMap_barMap_theta`**: the singular bar map of the Teichmüller character
  `θ : F̄_qˣ → ℂˣ` induces isomorphisms on simplicial mod-`p` homology in every degree.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.TopJoin
  StableAdams.ArithmeticFractureSquare.BorelGroups StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.DerivedBar
  StableAdams.ArithmeticFractureSquare.BarBorel StableAdams.ArithmeticFractureSquare.CircleJoin StableAdams.ArithmeticFractureSquare.TeichBar StableAdams.ArithmeticFractureSquare.PathModels
  StableAdams.ArithmeticFractureSquare.CubeAttachment StableAdams.ArithmeticFractureSquare.ProductJoin StableAdams.ArithmeticFractureSquare.SuspensionSmash
 StableAdams.ArithmeticFractureSquare.TorusBorel

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.FiniteFieldTorus

attribute [local instance] smashCoordAction

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (p : ℕ) [Fact p.Prime]

/-- The analytic classifying map `f = B^M θ_T : B^M G → B_T` as a morphism of spaces. -/
abbrev fT : TopCat.of (BM (Gdisc q)) ⟶ TopCat.of BT := TopCat.ofHom (fθ E.thetaT)

/-- **Rank one, analytic circle**: `B^M θ_T` is a mod-`p` homology isomorphism (acyclic fibre). -/
theorem isHomologyEquiv_fθ (hpq : p ≠ q) :
    IsHomologyEquiv (ModuleCat.of (ZMod p) (ZMod p)) (fT E) := by
  have hpos := (fiber_mod_p_acyclic E p hpq).2.2.2
  have hpc := pathConnectedSpace_pathFiber E
  intro n
  exact StableAdams.ArithmeticFractureSquare.SerreSS.isIso_singularHomology_of_acyclic_pathFiber (ZMod p) (fT E) _
    inferInstance (fun k => hpos (k + 1) (Nat.succ_pos k)) n

/-- **The bundle/bar transport**: `B^M θ` is a `k`-homology equivalence iff the realized singular
bar map `|B_sing θ|` is (natural classifying zigzag of weak equivalences). -/
theorem fθ_iff_barMap (k : Type) [Field k] {G : Type} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (θ : G →* Circle) :
    IsHomologyEquiv (ModuleCat.of k k) (TopCat.ofHom (fθ θ)) ↔
      IsHomologyEquiv (ModuleCat.of k k)
        (SSet.toTop.map (barMap (cgwhHom θ (continuous_hom_discrete θ)))) := by
  obtain ⟨w1, w2, w3, w4, w5, -, -, -⟩ := classifying_zigzag (closedHEP_one_discrete G) (bundleEM G)
    (joinIso G)
  obtain ⟨w1', w2', w3', w4', w5', -, -, -⟩ := classifying_zigzag closedHEP_one_circle bundleET
    (joinIso Circle)
  obtain ⟨n1, n2, n3, n4, n5⟩ := classifying_zigzag_natural (joinIso G) (joinIso Circle) (homPhi θ)
    (cgwhHom θ (continuous_hom_discrete θ)) (fun _ => rfl)
  have s1 := StableAdams.ArithmeticFractureSquare.TorusBorel.transfer_weak k
    (_root_.toContinuousMap (baseHomeo (bundleEM G))) (_root_.toContinuousMap (baseHomeo bundleET))
    (homPhi θ).f (balMap (homPhi θ) (ContinuousMap.id PUnit) (fun _ _ => rfl))
    (ContinuousMap.ext fun y => (n1 y).symm) w1 w1'
  have s2 := StableAdams.ArithmeticFractureSquare.TorusBorel.transfer_weak k (coefAug (bundleEM G) (trivLeft _))
    (coefAug bundleET (trivLeft _)) (balMap (homPhi θ) (ContinuousMap.id PUnit) (fun _ _ => rfl))
    (StableAdams.SimplicialSpaceRealization.map (coefBarMap (homPhi θ) (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap)
    n2.symm w2 w2'
  have s3 := StableAdams.ArithmeticFractureSquare.TorusBorel.transfer_weak k
    (StableAdams.SimplicialSpaceRealization.map (forgetMap (bundleEM G) (trivLeft _)))
    (StableAdams.SimplicialSpaceRealization.map (forgetMap bundleET (trivLeft _)))
    (StableAdams.SimplicialSpaceRealization.map (pointBarMap (homPhi θ) (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap)
    (StableAdams.SimplicialSpaceRealization.map (coefBarMap (homPhi θ) (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap)
    n3.symm w3 w3'
  have s4 := StableAdams.ArithmeticFractureSquare.TorusBorel.transfer_weak k
    (StableAdams.SimplicialSpaceRealization.qZ (pointBar (bundleEM G) (trivLeft _)))
    (StableAdams.SimplicialSpaceRealization.qZ (pointBar bundleET (trivLeft _)))
    (StableAdams.SimplicialSpaceRealization.map (pointBarMap (homPhi θ) (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap)
    (SSet.toTop.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap
      (pointBarMap (homPhi θ) (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap))).hom
    (ContinuousMap.ext fun x => (n4 x).symm) w4 w4'
  have s5 := StableAdams.ArithmeticFractureSquare.TorusBorel.transfer_weak k
    (_root_.toContinuousMap (pointRealHomeo (bundleEM G) (joinIso G)))
    (_root_.toContinuousMap (pointRealHomeo bundleET (joinIso Circle)))
    (SSet.toTop.map (barMap (cgwhHom θ (continuous_hom_discrete θ)))).hom
    (SSet.toTop.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap
      (pointBarMap (homPhi θ) (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap))).hom
    (ContinuousMap.ext fun x => (n5 x).symm) w5 w5'
  rw [s1, s2, ← s3, s4, ← s5]
  rfl

/-- **Unit comparison, converse direction**: a realized singular homology isomorphism comes from a
simplicial homology isomorphism. -/
theorem homologyMap_iso_of_toTop {R : Type} [CommRing R] {K L : SSet.{0}} (g : K ⟶ L)
    (hg : IsHomologyEquiv (ModuleCat.of R R) (SSet.toTop.map g)) (n : ℕ) :
    IsIso (SSet.homologyMap g (ModuleCat.of R R) n) := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (SimplicialModel.chainComplexMap_unit_naturality R g)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have h1 := SimplicialModel.isIso_homologyMap_unit R K n
  have h2 := SimplicialModel.isIso_homologyMap_unit R L n
  have h3 : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (TopCat.toSSet.map (SSet.toTop.map g)) (ModuleCat.of R R)) n) := hg n
  have h1' : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (sSetTopAdj.unit.app K) (ModuleCat.of R R)) n) := h1
  have h2' : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (sSetTopAdj.unit.app L) (ModuleCat.of R R)) n) := h2
  have hc : IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap g (ModuleCat.of R R)) n ≫
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (sSetTopAdj.unit.app L) (ModuleCat.of R R)) n) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _
    (HomologicalComplex.homologyMap (SSet.chainComplexMap (sSetTopAdj.unit.app L) (ModuleCat.of R R)) n)

/-- **Rank one, the singular bar of the Teichmüller character** `θ : F̄_qˣ → ℂˣ`: simplicial mod-`p`
homology isomorphism. -/
theorem isIso_homologyMap_barMap_theta (hpq : p ≠ q) (n : ℕ) :
    IsIso (SSet.homologyMap (barMap (StableAdams.ArithmeticFractureSquare.Radial.thetaHom E))
      (ModuleCat.of (ZMod p) (ZMod p)) n) := by
  have hT : IsHomologyEquiv (ModuleCat.of (ZMod p) (ZMod p))
      (SSet.toTop.map (barMap (cgwhHom E.thetaT (continuous_hom_discrete E.thetaT)))) :=
    (fθ_iff_barMap (ZMod p) E.thetaT).1 (isHomologyEquiv_fθ E p hpq)
  have h1 : IsIso (SSet.homologyMap (barMap (StableAdams.ArithmeticFractureSquare.Radial.thetaTHom E))
      (ModuleCat.of (ZMod p) (ZMod p)) n) := homologyMap_iso_of_toTop _ hT n
  have hW := StableAdams.ArithmeticFractureSquare.Radial.isWeakEquivalence_barMap_incl
  have hq := SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _ hW (ZMod p)
  have h2 : IsIso (SSet.homologyMap (barMap StableAdams.ArithmeticFractureSquare.Radial.inclHom)
      (ModuleCat.of (ZMod p) (ZMod p)) n) := (quasiIsoAt_iff_isIso_homologyMap _ n).1 (hq.quasiIsoAt n)
  rw [StableAdams.ArithmeticFractureSquare.Radial.barMap_theta_factor]
  change IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap
    (barMap (StableAdams.ArithmeticFractureSquare.Radial.thetaTHom E) ≫ barMap StableAdams.ArithmeticFractureSquare.Radial.inclHom)
      (ModuleCat.of (ZMod p) (ZMod p))) n)
  rw [show SSet.chainComplexMap (barMap (StableAdams.ArithmeticFractureSquare.Radial.thetaTHom E) ≫
      barMap StableAdams.ArithmeticFractureSquare.Radial.inclHom) (ModuleCat.of (ZMod p) (ZMod p)) =
      SSet.chainComplexMap (barMap (StableAdams.ArithmeticFractureSquare.Radial.thetaTHom E)) (ModuleCat.of (ZMod p) (ZMod p)) ≫
        SSet.chainComplexMap (barMap StableAdams.ArithmeticFractureSquare.Radial.inclHom) (ModuleCat.of (ZMod p) (ZMod p)) from
      CategoryTheory.Functor.map_comp _ _ _, HomologicalComplex.homologyMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

end StableAdams.ArithmeticFractureSquare.FiniteFieldTorus
