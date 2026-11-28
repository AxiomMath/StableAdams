module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PiZero
public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.ConeAcyclic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.LevelUniverseZero
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.LevelHomologyIso
import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.SimplyConnected
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `HN → Hℤ` is an isomorphism on every positive stable homotopy group

* `quasiIso_chainComplexMap_of_redChains`: reduced quasi-isomorphisms are unreduced ones (`τ₂` of the maps of
  short exact sequences `C(*) → C(X) → C̃(X)`);
* `isIso_singHomology_natToInt_all`: `ℕ → ℤ` is an isomorphism `H_j(Sing |∇(Hℕ)_{n+1}|; ℤ) ≅ H_j(Sing |∇(Hℤ)_{n+1}|; ℤ)`
  in **every** degree `j` (`quasiIso_redChains_natToInt` and the unit `K → Sing |K|`);
* `subsingleton_pi1_nablaLevel_all`: the levels `≥ 2` are simply connected at every point;
* **`bijective_map_natToInt_all`**: `natToInt` is bijective on every `π_j(|∇_{n+2}|)` (homology Whitehead);
* `isIso_colimMap_of_tail`: a map of `ℕ`-diagrams which is invertible from stage `m` on induces an isomorphism of
  colimits (the shift `k ↦ m + k` is final);
* **`isIso_stableHomotopyGroupMap_natToIntSpec_of_pos`**: `π_q(HN) → π_q(Hℤ)` is an isomorphism for every `q > 0`, through the
  literal `stableDiagramMap`/`colimMap` (`stableN0`, `stableS0`) with the final tail `k ↦ 2 + k`; the same argument
  gives every `q` (`isIso_stableHomotopyGroupMap_natToIntSpec_all`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Reduced quasi-isomorphisms are unreduced quasi-isomorphisms.** -/
theorem quasiIso_chainComplexMap_of_redChains {X Y : PtSSet.{0}} (f : X ⟶ Y)
    (h : QuasiIso (redChainsMap Cone.Zc f)) :
    QuasiIso (SSet.chainComplexMap (PtSSet.toSSet.map f) Cone.Zc) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h3 : ∀ i, IsIso (homologyMap (redSCMap f).τ₃ i) := fun i =>
    (quasiIsoAt_iff_isIso_homologyMap _ i).1 ((quasiIso_iff _).1 h i)
  have h1 : ∀ i, IsIso (homologyMap (redSCMap f).τ₁ i) := fun i => by
    change IsIso (homologyMap (𝟙 _) i); rw [homologyMap_id]; infer_instance
  exact HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂ (redSCMap f) (redSC_shortExact X)
    (redSC_shortExact Y) j (fun i _ => inferInstance) (h1 j) (h3 j) (fun k _ => inferInstance)

/-- **All-degree singular homology isomorphism of the realized positive levels.** -/
theorem isIso_singHomology_natToInt_all (n j : ℕ) :
    IsIso (homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (SSet.toTop.map
      (PtSSet.toSSet.map (GammaSpace.nablaLevelMap natToInt (n + 1))))) (ModuleCat.of ℤ ℤ)) j) := by
  let φ := GammaSpace.nablaLevelMap natToInt (n + 1)
  let R := ModuleCat.of ℤ ℤ
  have hq := quasiIso_chainComplexMap_of_redChains φ (quasiIso_redChains_natToInt n)
  have hunred : IsIso (homologyMap (SSet.chainComplexMap (PtSSet.toSSet.map φ) R) j) :=
    (quasiIsoAt_iff_isIso_homologyMap _ j).1 ((quasiIso_iff _).1 hq j)
  have u2 := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit ℤ
    (PtSSet.toSSet.obj ((MonoidGamma.gammaSpace ℤ).nablaLevel (n + 1))) j
  have sq2 := congrArg (fun f => homologyMap f j)
    (StableAdams.ArithmeticFractureSquare.SimplicialModel.chainComplexMap_unit_naturality ℤ (PtSSet.toSSet.map φ))
  simp only [homologyMap_comp] at sq2
  have : IsIso (homologyMap (SSet.chainComplexMap (sSetTopAdj.unit.app
      (PtSSet.toSSet.obj (natGammaSpace.nablaLevel (n + 1)))) R) j ≫
      homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (SSet.toTop.map (PtSSet.toSSet.map φ))) R) j) := by
    erw [← sq2]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hunred u2
  have u1 := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit ℤ
    (PtSSet.toSSet.obj (natGammaSpace.nablaLevel (n + 1))) j
  exact IsIso.of_isIso_comp_left (homologyMap (SSet.chainComplexMap
    (sSetTopAdj.unit.app (PtSSet.toSSet.obj (natGammaSpace.nablaLevel (n + 1)))) R) j) _

/-- **The levels `≥ 2` are simply connected at every point.** -/
theorem subsingleton_pi1_nablaLevel_all (B : GammaSpace.{0}) (n : ℕ)
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (n + 2)))) :
    Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (n + 2)))) x) := by
  have := pathConnectedSpace_nablaLevel B (n + 1)
  have := Whitehead.simplyConnected_of _ (subsingleton_pi_nablaLevel B (n + 2) 1 (by omega))
  exact (HomotopyGroup.pi1EquivFundamentalGroup (X := SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (n + 2))))
    (x := x)).injective.subsingleton

/-- **`natToInt` is bijective on every homotopy group of every level `≥ 2`.** -/
theorem bijective_map_natToInt_all (n j : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin j) (natToIntTop (n + 2)) (natToIntTop_realBase (n + 2))) := by
  have := pathConnectedSpace_nablaLevel natGammaSpace (n + 1)
  have := pathConnectedSpace_nablaLevel (MonoidGamma.gammaSpace ℤ) (n + 1)
  exact Whitehead.bijective_homotopyGroupMap_of_homology' (natToIntTop (n + 2))
    (subsingleton_pi1_nablaLevel_all natGammaSpace n) (subsingleton_pi1_nablaLevel_all _ n)
    (fun j => isIso_singHomology_natToInt_all (n + 1) j) j (natToIntTop_realBase (n + 2))

/-- The shift `k ↦ m + k` of `ℕ`. -/
abbrev natShift (m : ℕ) : ℕ ⥤ ℕ :=
  (show Monotone (fun k : ℕ => m + k) from fun _ _ h => Nat.add_le_add_left h m).functor

instance (m : ℕ) : (natShift m).Final :=
  (Monotone.final_functor_iff _).2 fun j => ⟨j, Nat.le_add_left j m⟩

/-- **A map of sequential diagrams invertible from stage `m` on is an isomorphism on colimits.** -/
theorem isIso_colimMap_of_tail {C : Type*} [Category C] [HasColimitsOfShape ℕ C] {F G : ℕ ⥤ C} (α : F ⟶ G)
    (m : ℕ) (h : ∀ k, IsIso (α.app (m + k))) : IsIso (colimMap α) := by
  have hw : IsIso (Functor.whiskerLeft (natShift m) α) := by
    have : ∀ k, IsIso ((Functor.whiskerLeft (natShift m) α).app k) := fun k => h k
    exact NatIso.isIso_of_isIso_app _
  have e := colimit.pre_map α (natShift m)
  have h1 : IsIso (colimit.pre F (natShift m)) := inferInstance
  have h2 : IsIso (colimit.pre G (natShift m)) := inferInstance
  have h3 : IsIso (colim.map (Functor.whiskerLeft (natShift m) α)) := inferInstance
  have : IsIso (colimit.pre F (natShift m) ≫ colim.map α) := by
    rw [e]; infer_instance
  have : IsIso (colim.map α) := IsIso.of_isIso_comp_left (colimit.pre F (natShift m)) _
  exact this

/-- `natToIntSpec` is bijective on every `π_{s+2}` of every level `N ≥ 2`. -/
theorem isIso_levelHom_natToIntSpec (N s : ℕ) (hN : 2 ≤ N) :
    IsIso (AddCommGrpCat.ofHom (Spectrum.levelHom natToIntSpec N s).toAdditive) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (basedHomotopyGroupMap (natToIntTop (n + 2)) (natToIntTop_realBase (n + 2)))
  rw [basedHomotopyGroupMap_eq_map]
  exact bijective_map_natToInt_all n (s + 2)

/-- **`π_q(HN) → π_q(Hℤ)` is an isomorphism for every `q`**, on the literal sequential diagrams with the final
tail from stage `2`. -/
theorem isIso_stableHomotopyGroupMap_natToIntSpec_all (q : ℤ) : IsIso (Spectrum.stableHomotopyGroupMap natToIntSpec q) := by
  refine isIso_colimMap_of_tail (Spectrum.stableDiagramMap natToIntSpec q) 2 fun k => ?_
  simp only [Spectrum.stableDiagramMap, NatTrans.ofSequence_app]
  exact isIso_levelHom_natToIntSpec _ _ (by omega)

/-- **`π_q(HN) → π_q(Hℤ)` is an isomorphism for every `q > 0`.** -/
theorem isIso_stableHomotopyGroupMap_natToIntSpec_of_pos (q : ℤ) (hq : 0 < q) :
    CategoryTheory.IsIso (StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap StableAdams.ConnectiveComplexKTheory.KGeom.natToIntSpec q) :=
  isIso_stableHomotopyGroupMap_natToIntSpec_all q

end StableAdams.ConnectiveComplexKTheory.HZ
