module

public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import all TauCeti.Algebra.Homology.ModuleCat.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Based.Deformation
import all TauCeti.AlgebraicTopology.Singular.Cubical.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Normalized
import all TauCeti.AlgebraicTopology.Singular.Cubical.Prism
import all TauCeti.Topology.Homotopy.GenLoop.Map
import all TauCeti.AlgebraicTopology.Singular.Cubical.Deformation
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cubical Hurewicz classes: basepoint change, spanning, and the transfer to normalized homology

Generic ingredients of the trivial monodromy on `H_n(Z⟨n⟩; R)`, through the
cubical Hurewicz classes `GenLoop.cubicalHurewicz R p` of Tau Ceti:

* `cubicalHurewicz_pathEnd`: the cubical Hurewicz class is invariant under basepoint change along
  a path (`Serre.pathEnd`), in degrees `≥ 2`: the cube swept out by the path lift has boundary
  `h - h'` in the normalized chains, its other faces depending on the time coordinate only;
* `mem_span_cubicalHurewicz`: if `πₖ(X, x) = 0` for `k < m + 2`, every class of
  `H^□_{m+2}(X; R)` is an `R`-combination of cubical Hurewicz classes of generalized loops at `x`
  (Eilenberg's based-cube retraction `basedCubeDeformation`, for every ring `R` in universe `u`;
  this is the surjectivity half of the Tau Ceti Hurewicz proof with general coefficients);
* `homologyMap_cubical_eq_id`: a self-map fixing every cubical Hurewicz class (at the given
  base point) induces the identity of `H^□_{m+2}(X; R)`;
* `nH_toSSet_map_eq_id_of_cubical`: the identity on cubical homology transfers to the identity
  on the normalized simplicial homology `H_n(N(Sing X; R))` used by the Serre local system
  (through natural cubical-simplicial comparison and Mathlib's normalization
  quasi-isomorphism).

The surjectivity argument is adapted from Tau Ceti's `Hurewicz/Isomorphism.lean` to an arbitrary
coefficient ring.
-/

open CategoryTheory TauCeti StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ConnectedCover

section Cubical

variable (R : Type u) [Ring R] {X : Type u} [TopologicalSpace X]

/-- The normalized cubical chain complex of `X` with coefficients `R`. -/
abbrev KC (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} R) ℕ :=
  (normalizedCubicalChainComplex R).obj (TopCat.of X)

/-- A generalized loop as a cycle. -/
def loopCycle {x : X} {n : ℕ} (p : Ω^ (Fin (n + 1)) X x) : (KC R X).cycles (n + 1) :=
  (KC R X).moduleCatCyclesMk (NormalizedCubicalChain.ofCube X R (p : SingularCube X (n + 1))) n
    (by simp) (by rw [normalizedCubicalChainComplex_obj_d_apply]; exact
      GenLoop.boundary_ofCube_eq_zero R p)

theorem iCycles_loopCycle {x : X} {n : ℕ} (p : Ω^ (Fin (n + 1)) X x) :
    (KC R X).iCycles (n + 1) (loopCycle R p) =
      NormalizedCubicalChain.ofCube X R (p : SingularCube X (n + 1)) :=
  HomologicalComplex.iCycles_moduleCatCyclesMk ..

theorem homologyπ_loopCycle {x : X} {n : ℕ} (p : Ω^ (Fin (n + 1)) X x) :
    (KC R X).homologyπ (n + 1) (loopCycle R p) = GenLoop.cubicalHurewicz R p :=
  GenLoop.homologyπ_eq_cubicalHurewicz R p (iCycles_loopCycle R p)

/-- **Basepoint change preserves the cubical Hurewicz class** (degrees `≥ 2`). -/
theorem cubicalHurewicz_pathEnd {x y : X} {m : ℕ} (δ : Path x y) (h : Ω^ (Fin (m + 2)) X x)
    {L : C(Cube (m + 2) × I, X)} (hL : IsPathLift δ (fun z => h z) L) :
    GenLoop.cubicalHurewicz R (pathEnd δ hL) = GenLoop.cubicalHurewicz R h := by
  let H : ContinuousMap.Homotopy (h : C(Fin (m + 2) → I, X))
      ((pathEnd δ hL : Ω^ (Fin (m + 2)) X y) : C(Fin (m + 2) → I, X)) :=
    { toFun := fun q => L (q.2, q.1)
      continuous_toFun := L.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun z => hL.1 z
      map_one_left := fun _ => rfl }
  have hb : ∀ (j : Fin (m + 2)) (t : I), (t = 0 ∨ t = 1) → ∀ w : Fin (m + 1) → I,
      Fin.insertNth j t w ∈ cubeBoundary (m + 2) := fun j t ht w =>
    ⟨j, by rwa [Fin.insertNth_apply_same]⟩
  have hdeg : ∀ (j : Fin (m + 2)) (t : I), (t = 0 ∨ t = 1) →
      SingularCube.IsDegenerate (SingularCube.prism H
        (SingularCube.face j t (ContinuousMap.id (Fin (m + 2) → I)))) := by
    intro j t ht
    refine ⟨1, fun x' s => ?_⟩
    simp only [SingularCube.prism_apply, SingularCube.face_apply, ContinuousMap.id_apply]
    change L (_, _) = L (_, _)
    rw [hL.2 _ (hb j t ht _), hL.2 _ (hb j t ht _),
      Function.update_of_ne (show (0 : Fin (m + 2)) ≠ 1 by simp)]
  rw [← homologyπ_loopCycle, ← homologyπ_loopCycle]
  refine (HomologicalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d _ (m := m + 3)
    (NormalizedCubicalChain.ofCube X R (SingularCube.prism H (ContinuousMap.id _))) ?_).symm
  rw [iCycles_loopCycle, iCycles_loopCycle, normalizedCubicalChainComplex_obj_d_apply,
    NormalizedCubicalChain.boundary_ofCube, Fin.sum_univ_succ, SingularCube.face_zero_prism,
    SingularCube.face_one_prism,
    Finset.sum_eq_zero fun j _ => by
      rw [SingularCube.face_succ_prism, SingularCube.face_succ_prism,
        NormalizedCubicalChain.ofCube_eq_zero R (hdeg j 0 (.inl rfl)),
        NormalizedCubicalChain.ofCube_eq_zero R (hdeg j 1 (.inr rfl)), sub_self, smul_zero]]
  simp only [Fin.val_zero, pow_zero, one_smul, add_zero]
  rfl

/-! ### Spanning by Hurewicz classes -/

section Span

variable {x : X} {m : ℕ}

private abbrev chainEquiv' (n : ℕ) : (KC R X).X n ≃ₗ[R] NormalizedCubicalChain X R n :=
  normalizedCubicalChainComplexXEquiv (TopCat.of X) n

private theorem boundary_eq_zero_of_mem_basedSpan {g : NormalizedCubicalChain X R (m + 2)}
    (hg : g ∈ Submodule.span R
      (NormalizedCubicalChain.ofCube X R '' {c | c.IsBased (m + 2) x})) :
    NormalizedCubicalChain.boundary X R (m + 1) g = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨c, hc, rfl⟩ := hg
      let p : Ω^ (Fin (m + 2)) X x := ⟨c, SingularCube.isBased_iff_mem_genLoop.1 hc⟩
      exact GenLoop.boundary_ofCube_eq_zero R p
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

private def basedCycle' (g : NormalizedCubicalChain X R (m + 2))
    (hg : g ∈ Submodule.span R
      (NormalizedCubicalChain.ofCube X R '' {c | c.IsBased (m + 2) x})) :
    (KC R X).cycles (m + 2) :=
  (KC R X).moduleCatCyclesMk ((chainEquiv' R (m + 2)).symm g) (m + 1) (by simp)
    (by
      apply (chainEquiv' R (m + 1)).injective
      rw [normalizedCubicalChainComplexXEquiv_d_apply, LinearEquiv.apply_symm_apply,
        boundary_eq_zero_of_mem_basedSpan R hg, map_zero])

private theorem iCycles_basedCycle' (g : NormalizedCubicalChain X R (m + 2))
    (hg : g ∈ Submodule.span R
      (NormalizedCubicalChain.ofCube X R '' {c | c.IsBased (m + 2) x})) :
    chainEquiv' R (m + 2) ((KC R X).iCycles (m + 2) (basedCycle' R g hg)) = g := by
  rw [basedCycle', HomologicalComplex.iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]

private theorem homologyπ_basedCycle'_mem (g : NormalizedCubicalChain X R (m + 2))
    (hg : g ∈ Submodule.span R
      (NormalizedCubicalChain.ofCube X R '' {c | c.IsBased (m + 2) x})) :
    (KC R X).homologyπ (m + 2) (basedCycle' R g hg) ∈ Submodule.span R
      (Set.range (fun p : Ω^ (Fin (m + 2)) X x => GenLoop.cubicalHurewicz R p)) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨c, hc, rfl⟩ := hg
      let p : Ω^ (Fin (m + 2)) X x := ⟨c, SingularCube.isBased_iff_mem_genLoop.1 hc⟩
      refine Submodule.subset_span ⟨p, ?_⟩
      refine (GenLoop.homologyπ_eq_cubicalHurewicz R p ?_).symm
      apply (chainEquiv' R (m + 2)).injective
      rw [iCycles_basedCycle']
      rfl
  | zero =>
      have hz : basedCycle' R (x := x) (0 : NormalizedCubicalChain X R (m + 2))
          (Submodule.zero_mem _) = 0 := by
        apply (KC R X).moduleCat_iCycles_injective
        apply (chainEquiv' R (m + 2)).injective
        rw [iCycles_basedCycle', map_zero, map_zero]
      rw [hz, map_zero]
      exact Submodule.zero_mem _
  | add a b ha hb hha hhb =>
      have h : basedCycle' R (a + b) (Submodule.add_mem _ ha hb) =
          basedCycle' R a ha + basedCycle' R b hb := by
        apply (KC R X).moduleCat_iCycles_injective
        apply (chainEquiv' R (m + 2)).injective
        simp only [map_add, iCycles_basedCycle']
      rw [h, map_add]
      exact Submodule.add_mem _ hha hhb
  | smul r a ha hha =>
      have h : basedCycle' R (r • a) (Submodule.smul_mem _ r ha) = r • basedCycle' R a ha := by
        apply (KC R X).moduleCat_iCycles_injective
        apply (chainEquiv' R (m + 2)).injective
        simp only [map_smul, iCycles_basedCycle']
      rw [h, map_smul]
      exact Submodule.smul_mem _ r hha

/-- **The Hurewicz classes span** `H^□_{m+2}(X; R)` when `πₖ(X, x) = 0` for `k < m + 2`. -/
theorem mem_span_cubicalHurewicz (hX : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (a : (KC R X).homology (m + 2)) :
    a ∈ Submodule.span R
      (Set.range (fun p : Ω^ (Fin (m + 2)) X x => GenLoop.cubicalHurewicz R p)) := by
  obtain ⟨z, rfl⟩ := (KC R X).moduleCat_homologyπ_surjective (m + 2) a
  let D := basedCubeDeformation hX
  let g : NormalizedCubicalChain X R (m + 2) :=
    D.endChain R (m + 2) (chainEquiv' R (m + 2) ((KC R X).iCycles (m + 2) z))
  have hg : g ∈ Submodule.span R
      (NormalizedCubicalChain.ofCube X R '' {c | c.IsBased (m + 2) x}) :=
    D.endChain_mem_span R _
  have hcycle : basedCycle' R g hg =
      HomologicalComplex.cyclesMap (D.endChainMap R) (m + 2) z := by
    apply (KC R X).moduleCat_iCycles_injective
    apply (chainEquiv' R (m + 2)).injective
    refine (iCycles_basedCycle' R g hg).trans ?_
    have h1 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (D.endChainMap R) (m + 2)) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
    rw [h1]
    rfl
  have hz : (KC R X).homologyπ (m + 2) z = (KC R X).homologyπ (m + 2) (basedCycle' R g hg) := by
    rw [hcycle]
    calc
      (KC R X).homologyπ (m + 2) z =
          HomologicalComplex.homologyMap (D.endChainMap R) (m + 2)
            ((KC R X).homologyπ (m + 2) z) := by
        have hm := Homotopy.homologyMap_eq
          (CubeDeformation.endHomotopy (X := TopCat.of X) D.toCubeDeformation R)
          (m + 2)
        simpa only [HomologicalComplex.homologyMap_id, ModuleCat.id_apply] using
          (ConcreteCategory.congr_hom hm ((KC R X).homologyπ (m + 2) z))
      _ = (KC R X).homologyπ (m + 2)
          (HomologicalComplex.cyclesMap (D.endChainMap R) (m + 2) z) := by
        simpa only [ModuleCat.comp_apply] using
          (ConcreteCategory.congr_hom
            (HomologicalComplex.homologyπ_naturality (D.endChainMap R) (m + 2)) z)
  rw [hz]
  exact homologyπ_basedCycle'_mem R g hg

/-- **A self-map fixing every cubical Hurewicz class at `x` is the identity on
`H^□_{m+2}(X; R)`** when `πₖ(X, x) = 0` for `k < m + 2`. -/
theorem homologyMap_cubical_eq_id (hX : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (φ : C(X, X))
    (hφ : ∀ p : Ω^ (Fin (m + 2)) X x,
      GenLoop.cubicalHurewicz R (GenLoop.map φ rfl p) = GenLoop.cubicalHurewicz R p) :
    HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom φ))
      (m + 2) = 𝟙 _ := by
  ext a
  change (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
    (TopCat.ofHom φ)) (m + 2)).hom a = a
  induction mem_span_cubicalHurewicz R hX a using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨p, rfl⟩ := ha
      exact (GenLoop.cubicalHurewicz_map R φ rfl p).symm.trans (hφ p)
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, ha]

end Span

end Cubical

/-! ### Transfer to normalized simplicial homology -/

section Transfer

open StableAdams.ArithmeticFractureSquare.SimplicialModel

variable (R : Type u) [CommRing R]

/-- **The identity on cubical homology is the identity on normalized simplicial homology** of the
singular complex. -/
theorem nH_toSSet_map_eq_id_of_cubical {X : TopCat.{u}} (φ : X ⟶ X) (n : ℕ)
    (h : HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map φ) n = 𝟙 _) :
    nH R n (TopCat.toSSet.map φ) = 𝟙 _ := by
  have hsing : HomologicalComplex.homologyMap ((singularChains R).map φ) n = 𝟙 _ := by
    rw [← cancel_mono (singularCubicalHomologyIso R X n).hom,
      singularCubicalHomologyIso_hom_naturality, h, Category.comp_id, Category.id_comp]
  have hnat := (TopCat.toSSet.obj X).toNormalizedChainComplex_normalizedChainComplexMap
    (TopCat.toSSet.map φ) (ModuleCat.of R R)
  have hH := congrArg (fun f => HomologicalComplex.homologyMap f n) hnat
  simp only [HomologicalComplex.homologyMap_comp] at hH
  have hsing' : HomologicalComplex.homologyMap
      (SSet.chainComplexMap (TopCat.toSSet.map φ) (ModuleCat.of R R)) n = 𝟙 _ := hsing
  rw [hsing', Category.id_comp] at hH
  rw [← cancel_epi (HomologicalComplex.homologyMap
    ((TopCat.toSSet.obj X).toNormalizedChainComplex (ModuleCat.of R R)) n), Category.comp_id]
  exact hH

end Transfer

end StableAdams.ArithmeticFractureSquare.ConnectedCover
