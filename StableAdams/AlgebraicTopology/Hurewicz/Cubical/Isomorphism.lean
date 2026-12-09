module

import all TauCeti.Algebra.Homology.ModuleCat.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Based.Deformation
import all TauCeti.AlgebraicTopology.Singular.Cubical.Based.HomotopyClass
import all TauCeti.AlgebraicTopology.Singular.Cubical.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Normalized
import all TauCeti.AlgebraicTopology.Singular.Cubical.Deformation
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Based.HomotopyClass
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cubical Hurewicz isomorphism in every universe

Tau Ceti proves the cubical Hurewicz isomorphism
`HomotopyGroup.cubicalHurewiczAddEquiv` only for spaces in `Type`, because its chain complexes
`normalizedCubicalChainComplex R : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ` need the
coefficient ring in the universe of the space, and integral coefficients `ℤ : Type` force
`u = 0`. Here the same proof is carried out for `X : Type u` with the coefficient ring
`ULift.{u} ℤ`:

* `basedClassHomU`: the based-class map on normalized `ULift ℤ`-chains, killing boundaries of
  combinations of based cubes (the face relation, transported from integral version);
* `cubicalHurewiczAddEquivU`: for `X` with `π_k(X, x)` trivial for `k < n + 2`, the cubical
  Hurewicz homomorphism `π_{n+2}(X, x) → H^□_{n+2}(X; ULift ℤ)` is bijective;
* `hurewiczU`: composed with the cubical-simplicial comparison, an additive equivalence
  `π_{n+2}(X, x) ≃+ H_{n+2}(X; ULift ℤ)` of ordinary singular homology, with forward map the
  transported cubical Hurewicz map, natural in based maps with no connectivity hypothesis
  (`hurewiczHomU_naturality`).

Adapted from Tau Ceti (Apache 2.0), `AlgebraicTopology/Homotopy/Hurewicz/Isomorphism.lean` and
`Comparison.lean`, to coefficients `ULift ℤ`.
-/

noncomputable section

open CategoryTheory TauCeti
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare.AbelianPresentation

/-- Integral coefficients in universe `u`: `ULift ℤ`, as a type synonym so that no scalar
action of `ULift ℤ` other than the module structure is found by instance search. -/
def KZ : Type u := ULift.{u} ℤ

instance : CommRing KZ.{u} := inferInstanceAs (CommRing (ULift.{u} ℤ))

/-- The ring isomorphism `KZ ≃+* ℤ`. -/
def kzEquiv : KZ.{u} ≃+* ℤ := ULift.ringEquiv

theorem kzEquiv_symm_intCast (m : ℤ) : kzEquiv.{u}.symm m = (m : KZ.{u}) := map_intCast _ m

/-- In every `KZ`-module the scalar action is the integer action. -/
theorem kz_smul_eq_zsmul {M : Type*} [AddCommGroup M] [Module KZ.{u} M] (r : KZ.{u}) (v : M) :
    r • v = kzEquiv r • v := by
  conv_lhs => rw [← kzEquiv.{u}.symm_apply_apply r, kzEquiv_symm_intCast]
  exact Int.cast_smul_eq_zsmul KZ.{u} (kzEquiv r) v

theorem kzEquiv_neg_one_pow (m : ℕ) : kzEquiv.{u} ((-1 : KZ.{u}) ^ m) = (-1 : ℤ) ^ m := by
  simp

variable {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}

/-- `π_m(X, x)`, written additively, as a `KZ`-module through `KZ ≃+* ℤ`. -/
instance instModuleKZAdditiveHomotopyGroup (m : ℕ) :
    Module KZ.{u} (Additive (HomotopyGroup (Fin (m + 2)) X x)) :=
  Module.compHom _ kzEquiv.{u}.toRingHom

open NormalizedCubicalChain SingularCube in
/-- The based-class map on normalized `ULift ℤ`-chains: a based cube goes to its class, every
other cube to zero. -/
def basedClassHomU (x : X) (n : ℕ) :
    NormalizedCubicalChain X KZ.{u} (n + 2) →ₗ[KZ.{u}]
      Additive (HomotopyGroup (Fin (n + 2)) X x) :=
  (CubicalChain.degenerate X KZ.{u} (n + 2)).liftQ
    (Finsupp.linearCombination KZ.{u} fun c ↦ Additive.ofMul (basedClass x c)) <| by
      rw [CubicalChain.degenerate_def, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      simp [basedClass_of_isDegenerate hc]

open NormalizedCubicalChain SingularCube in
theorem basedClassHomU_ofCube (c : SingularCube X (n + 2)) :
    basedClassHomU x n (ofCube X KZ.{u} c) = Additive.ofMul (basedClass x c) := by
  simp [basedClassHomU, ofCube_def]

open NormalizedCubicalChain SingularCube in
theorem basedClassHomU_ofCube_of_isBased {c : SingularCube X (n + 2)}
    (hc : c.IsBased (n + 2) x) :
    basedClassHomU x n (ofCube X KZ.{u} c) =
      Additive.ofMul (α := HomotopyGroup (Fin (n + 2)) X x)
        ⟦⟨c, isBased_iff_mem_genLoop.1 hc⟩⟧ := by
  rw [basedClassHomU_ofCube, basedClass_of_isBased hc]

open NormalizedCubicalChain SingularCube in
/-- The face relation with `ULift ℤ` coefficients, from integral version. -/
theorem basedClassHomU_boundary_ofCube {c : SingularCube X (n + 3)}
    (hc : c.IsBased (n + 2) x) :
    basedClassHomU x n (boundary X KZ.{u} (n + 2) (ofCube X KZ.{u} c)) = 0 := by
  have h := basedClassHom_boundary_ofCube (x := x) hc
  rw [NormalizedCubicalChain.boundary_ofCube] at h ⊢
  simp only [map_sum, map_smul, map_sub, basedClassHom_ofCube] at h
  simp only [map_sum, map_smul, map_sub, basedClassHomU_ofCube]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
  rw [kz_smul_eq_zsmul, kzEquiv_neg_one_pow]

open NormalizedCubicalChain SingularCube in
theorem basedClassHomU_boundary_of_mem_span {g : NormalizedCubicalChain X KZ.{u} (n + 3)}
    (hg : g ∈ Submodule.span KZ.{u} (ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x})) :
    basedClassHomU x n (boundary X KZ.{u} (n + 2) g) = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact basedClassHomU_boundary_ofCube hc
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul a _ _ h => simp [h]

/-! ### The isomorphism -/

private abbrev K (X : Type u) [TopologicalSpace X] :=
  (normalizedCubicalChainComplex KZ.{u}).obj (TopCat.of X)

private abbrev chainEquiv : (K X).X n ≃ₗ[KZ.{u}] NormalizedCubicalChain X KZ.{u} n :=
  normalizedCubicalChainComplexXEquiv (TopCat.of X) n

private abbrev chainOf (g : NormalizedCubicalChain X KZ.{u} n) : (K X).X n :=
  chainEquiv.symm g

private abbrev chainTo (g : (K X).X n) : NormalizedCubicalChain X KZ.{u} n :=
  chainEquiv g

private theorem chainTo_chainOf (g : NormalizedCubicalChain X KZ.{u} n) :
    chainTo (chainOf g) = g :=
  chainEquiv.apply_symm_apply g

private theorem boundary_eq_zero_of_mem_basedSpan
    {g : NormalizedCubicalChain X KZ.{u} (n + 2)}
    (hg : g ∈ Submodule.span KZ.{u}
      (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x})) :
    NormalizedCubicalChain.boundary X KZ.{u} (n + 1) g = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨c, hc, rfl⟩ := hg
      let p : Ω^ (Fin (n + 2)) X x :=
        ⟨c, SingularCube.isBased_iff_mem_genLoop.1 hc⟩
      exact GenLoop.boundary_ofCube_eq_zero KZ.{u} p
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

private def basedCycle (g : NormalizedCubicalChain X KZ.{u} (n + 2))
    (hg : g ∈ Submodule.span KZ.{u}
      (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x})) :
    (K X).cycles (n + 2) :=
  (K X).moduleCatCyclesMk (chainOf g) (n + 1) (by simp)
    (by
      apply chainEquiv.injective
      calc
        chainTo ((K X).d (n + 2) (n + 1) (chainOf g)) =
            NormalizedCubicalChain.boundary X KZ.{u} (n + 1) (chainTo (chainOf g)) :=
          normalizedCubicalChainComplexXEquiv_d_apply (TopCat.of X) (n + 1) (chainOf g)
        _ = NormalizedCubicalChain.boundary X KZ.{u} (n + 1) g := by rw [chainTo_chainOf]
        _ = 0 := boundary_eq_zero_of_mem_basedSpan hg
        _ = chainTo 0 := (map_zero chainEquiv).symm)

private theorem iCycles_basedCycle (g : NormalizedCubicalChain X KZ.{u} (n + 2))
    (hg : g ∈ Submodule.span KZ.{u}
      (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x})) :
    chainTo ((K X).iCycles (n + 2) (basedCycle g hg)) = g := by
  calc
    chainTo ((K X).iCycles (n + 2) (basedCycle g hg)) = chainTo (chainOf g) :=
      congrArg chainTo ((K X).iCycles_moduleCatCyclesMk (n + 2) (chainOf g)
        (n + 1) (by simp) _)
    _ = g := chainTo_chainOf g

private theorem basedCycle_add
    (a b : NormalizedCubicalChain X KZ.{u} (n + 2))
    (ha : a ∈ Submodule.span KZ.{u}
      (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x}))
    (hb : b ∈ Submodule.span KZ.{u}
      (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x})) :
    basedCycle (a + b) (Submodule.add_mem _ ha hb) = basedCycle a ha + basedCycle b hb := by
  apply (K X).moduleCat_iCycles_injective
  apply chainEquiv.injective
  simp only [map_add, iCycles_basedCycle]

private theorem basedCycle_smul
    (r : KZ.{u}) (a : NormalizedCubicalChain X KZ.{u} (n + 2))
    (ha : a ∈ Submodule.span KZ.{u}
      (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x})) :
    basedCycle (r • a) (Submodule.smul_mem _ r ha) = r • basedCycle a ha := by
  apply (K X).moduleCat_iCycles_injective
  apply chainEquiv.injective
  simp only [map_smul, iCycles_basedCycle]

private theorem cubicalHurewiczHom_ofMul_mk (p : Ω^ (Fin (n + 2)) X x) :
    HomotopyGroup.cubicalHurewiczHom KZ.{u} (n + 1)
        (Additive.ofMul (α := HomotopyGroup (Fin (n + 2)) X x) ⟦p⟧) =
      GenLoop.cubicalHurewicz KZ.{u} p :=
  (HomotopyGroup.cubicalHurewiczHom_apply KZ.{u} (n + 1) _).trans
    (HomotopyGroup.cubicalHurewicz_mk KZ.{u} (n + 1) p)

private theorem cubicalHurewiczHom_basedClassHomU
    (g : NormalizedCubicalChain X KZ.{u} (n + 2))
    (hg : g ∈ Submodule.span KZ.{u}
      (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x})) :
    HomotopyGroup.cubicalHurewiczHom KZ.{u} (n + 1) (basedClassHomU x n g) =
      (K X).homologyπ (n + 2) (basedCycle g hg) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨c, hc, rfl⟩ := hg
      let p : Ω^ (Fin (n + 2)) X x :=
        ⟨c, SingularCube.isBased_iff_mem_genLoop.1 hc⟩
      have hbc : basedClassHomU x n (NormalizedCubicalChain.ofCube X KZ.{u} c) =
          Additive.ofMul (α := HomotopyGroup (Fin (n + 2)) X x) ⟦p⟧ := by
        simpa only [p] using basedClassHomU_ofCube_of_isBased hc
      rw [hbc, cubicalHurewiczHom_ofMul_mk]
      exact (GenLoop.homologyπ_eq_cubicalHurewicz KZ.{u} p (by
        apply (@chainEquiv X _ (n + 2)).injective
        calc
          chainTo ((K X).iCycles (n + 2)
              (basedCycle (NormalizedCubicalChain.ofCube X KZ.{u} c)
                (Submodule.subset_span ⟨c, hc, rfl⟩))) =
              NormalizedCubicalChain.ofCube X KZ.{u} c :=
            iCycles_basedCycle _ _
          _ = chainTo (chainOf (NormalizedCubicalChain.ofCube X KZ.{u} c)) :=
            (chainTo_chainOf _).symm)).symm
  | zero =>
      have hzero : (0 : NormalizedCubicalChain X KZ.{u} (n + 2)) ∈ Submodule.span KZ.{u}
          (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x}) :=
        Submodule.zero_mem _
      have hz : basedCycle (x := x) (0 : NormalizedCubicalChain X KZ.{u} (n + 2)) hzero = 0 := by
        apply (K X).moduleCat_iCycles_injective
        rw [map_zero]
        apply chainEquiv.injective
        exact (iCycles_basedCycle 0 hzero).trans (map_zero chainEquiv).symm
      simp [hz]
  | add a b ha hb hha hhb =>
      rw [map_add, map_add, hha, hhb, basedCycle_add a b ha hb]
      exact (map_add _ _ _).symm
  | smul r a ha hha =>
      rw [map_smul, kz_smul_eq_zsmul, map_zsmul, hha, basedCycle_smul r a ha, map_smul,
        kz_smul_eq_zsmul]

private theorem cubicalHurewiczHom_surjective
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Function.Surjective (HomotopyGroup.cubicalHurewiczHom (X := X) (x := x) KZ.{u} (n + 1)) := by
  intro a
  obtain ⟨z, rfl⟩ := (K X).moduleCat_homologyπ_surjective (n + 2) a
  let D := basedCubeDeformation hX
  let g : NormalizedCubicalChain X KZ.{u} (n + 2) :=
    D.endChain KZ.{u} (n + 2) (chainTo ((K X).iCycles (n + 2) z))
  have hg : g ∈ Submodule.span KZ.{u}
      (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x}) :=
    D.endChain_mem_span KZ.{u} _
  refine ⟨basedClassHomU x n g, ?_⟩
  rw [cubicalHurewiczHom_basedClassHomU g hg]
  have hcycle : basedCycle g hg =
      HomologicalComplex.cyclesMap (D.endChainMap KZ.{u}) (n + 2) z := by
    apply (K X).moduleCat_iCycles_injective
    apply chainEquiv.injective
    refine (iCycles_basedCycle g hg).trans ?_
    have h1 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (D.endChainMap KZ.{u}) (n + 2)) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
    rw [h1]
    rfl
  rw [hcycle]
  calc
    (K X).homologyπ (n + 2)
        (HomologicalComplex.cyclesMap (D.endChainMap KZ.{u}) (n + 2) z) =
        HomologicalComplex.homologyMap (D.endChainMap KZ.{u}) (n + 2)
          ((K X).homologyπ (n + 2) z) := by
            simpa only [ModuleCat.comp_apply] using
              (ConcreteCategory.congr_hom
                (HomologicalComplex.homologyπ_naturality (D.endChainMap KZ.{u}) (n + 2)) z).symm
    _ = (K X).homologyπ (n + 2) z := by
      have hm := Homotopy.homologyMap_eq
        (CubeDeformation.endHomotopy (X := TopCat.of X) D.toCubeDeformation KZ.{u})
        (n + 2)
      simpa only [HomologicalComplex.homologyMap_id, ModuleCat.id_apply] using
        (ConcreteCategory.congr_hom hm ((K X).homologyπ (n + 2) z)).symm

private theorem cubicalHurewiczHom_injective
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Function.Injective (HomotopyGroup.cubicalHurewiczHom (X := X) (x := x) KZ.{u} (n + 1)) := by
  suffices hzero : ∀ a, HomotopyGroup.cubicalHurewiczHom KZ.{u} (n + 1) a = 0 → a = 0 by
    intro a b hab
    rw [← sub_eq_zero]
    apply hzero (a - b)
    rw [map_sub, hab, sub_self]
  intro a ha
  induction a using Additive.rec with
  | ofMul q =>
    induction q using Quotient.inductionOn with
    | _ p =>
      let p' : Ω^ (Fin (n + 2)) X x := p
      rw [cubicalHurewiczHom_ofMul_mk] at ha
      have hp : SingularCube.IsBased (n + 2) x p'.1 :=
        SingularCube.isBased_iff_mem_genLoop.2 p'.2
      let g := NormalizedCubicalChain.ofCube X KZ.{u} p'.1
      have hg : g ∈ Submodule.span KZ.{u}
          (NormalizedCubicalChain.ofCube X KZ.{u} '' {c | c.IsBased (n + 2) x}) :=
        Submodule.subset_span ⟨p', hp, rfl⟩
      rw [← GenLoop.homologyπ_eq_cubicalHurewicz KZ.{u} p' (by
        apply (@chainEquiv X _ (n + 2)).injective
        exact (iCycles_basedCycle g hg).trans (chainTo_chainOf g).symm)] at ha
      obtain ⟨b, hb⟩ := ((K X).moduleCat_homologyπ_eq_zero_iff (m := n + 3) (by simp)
        (basedCycle g hg)).1 ha
      have hboundary :
          NormalizedCubicalChain.boundary X KZ.{u} (n + 2) (chainTo b) = g := by
        have hi := congrArg (fun z ↦ (K X).iCycles (n + 2) z) hb
        have hi' := congrArg chainTo hi
        calc
          NormalizedCubicalChain.boundary X KZ.{u} (n + 2) (chainTo b) =
              chainTo ((K X).d (n + 3) (n + 2) b) :=
            (normalizedCubicalChainComplexXEquiv_d_apply (TopCat.of X) (n + 2) b).symm
          _ = chainTo ((K X).iCycles (n + 2)
                ((K X).toCycles (n + 3) (n + 2) b)) := by
            exact congrArg chainTo
              (ConcreteCategory.congr_hom
                (HomologicalComplex.toCycles_i (K X) (n + 3) (n + 2)) b).symm
          _ = g := by
            exact hi'.trans (iCycles_basedCycle g hg)
      let D := basedCubeDeformation hX
      have hclass : basedClassHomU x n g = 0 := by
        calc
          basedClassHomU x n g = basedClassHomU x n (D.endChain KZ.{u} (n + 2) g) := by
                  simp only [g, D.endChain_ofCube, D.endCube_of_isBased hp]
          _ = basedClassHomU x n (D.endChain KZ.{u} (n + 2)
                  (NormalizedCubicalChain.boundary X KZ.{u} (n + 2) (chainTo b))) := by
                    rw [hboundary]
          _ = basedClassHomU x n (NormalizedCubicalChain.boundary X KZ.{u} (n + 2)
                  (D.endChain KZ.{u} (n + 3) (chainTo b))) := by
                    rw [D.boundary_endChain]
          _ = 0 := basedClassHomU_boundary_of_mem_span
            (D.endChain_mem_span KZ.{u} (chainTo b))
      simpa only [basedClassHomU_ofCube, SingularCube.basedClass_coe, g, p'] using hclass

/-- **The cubical Hurewicz isomorphism in universe `u`.** If `π_k(X, x)` is trivial for every
`k < n + 2`, the degree-`n + 2` cubical Hurewicz homomorphism with coefficients `ULift ℤ` is an
additive equivalence. -/
def cubicalHurewiczAddEquivU
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      ((normalizedCubicalChainComplex KZ.{u}).obj (TopCat.of X)).homology (n + 2) :=
  AddEquiv.ofBijective (HomotopyGroup.cubicalHurewiczHom KZ.{u} (n + 1))
    ⟨cubicalHurewiczHom_injective hX, cubicalHurewiczHom_surjective hX⟩

/-- The singular Hurewicz homomorphism `π_{n+1}(X, x) → H_{n+1}(X; ULift ℤ)`: the cubical
Hurewicz class transported by the inverse cubical--simplicial comparison. No connectivity is
assumed. -/
def hurewiczHomU (x : X) (n : ℕ) :
    Additive (HomotopyGroup (Fin (n + 1)) X x) →+
      ((singularChains KZ.{u}).obj (TopCat.of X)).homology (n + 1) :=
  (singularCubicalHomologyIso KZ.{u} (TopCat.of X) (n + 1)).inv.hom.toAddMonoidHom.comp
    (HomotopyGroup.cubicalHurewiczHom KZ.{u} n)

theorem hurewiczHomU_apply (a : Additive (HomotopyGroup (Fin (n + 1)) X x)) :
    hurewiczHomU x n a = (singularCubicalHomologyIso KZ.{u} (TopCat.of X) (n + 1)).inv
      (HomotopyGroup.cubicalHurewiczHom KZ.{u} n a) := rfl

/-- **Naturality of the singular Hurewicz homomorphism** in based maps, with no connectivity
hypothesis. -/
theorem hurewiczHomU_naturality {Y : Type u} [TopologicalSpace Y] {y : Y}
    (f : C(X, Y)) (hf : f x = y) (a : Additive (HomotopyGroup (Fin (n + 1)) X x)) :
    HomologicalComplex.homologyMap ((singularChains KZ.{u}).map (TopCat.ofHom f)) (n + 1)
        (hurewiczHomU x n a) =
      hurewiczHomU y n (Additive.ofMul (HomotopyGroup.map f hf a.toMul)) := by
  have hcomp :
      (singularCubicalHomologyIso KZ.{u} (TopCat.of X) (n + 1)).inv ≫
          HomologicalComplex.homologyMap ((singularChains KZ.{u}).map (TopCat.ofHom f)) (n + 1) =
        HomologicalComplex.homologyMap
            ((normalizedCubicalChainComplex KZ.{u}).map (TopCat.ofHom f)) (n + 1) ≫
          (singularCubicalHomologyIso KZ.{u} (TopCat.of Y) (n + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact singularCubicalHomologyIso_hom_naturality (k := KZ.{u}) (TopCat.ofHom f) (n + 1)
  rw [hurewiczHomU_apply, hurewiczHomU_apply, ← ModuleCat.comp_apply, hcomp,
    ModuleCat.comp_apply, HomotopyGroup.cubicalHurewiczHom_apply,
    HomotopyGroup.cubicalHurewiczHom_apply]
  exact congrArg (singularCubicalHomologyIso KZ.{u} (TopCat.of Y) (n + 1)).inv.hom
    (HomotopyGroup.cubicalHurewicz_map KZ.{u} n f hf a.toMul).symm

/-- **The Hurewicz isomorphism in universe `u`.** If `π_k(X, x)` is trivial for every
`k < n + 2`, then `π_{n+2}(X, x)` is additively equivalent to `H_{n+2}(X; ULift ℤ)`; the forward
map is `hurewiczHomU`. -/
def hurewiczU (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      ((singularChains KZ.{u}).obj (TopCat.of X)).homology (n + 2) :=
  (cubicalHurewiczAddEquivU hX).trans
    (singularCubicalHomologyIso KZ.{u} (TopCat.of X) (n + 2)).symm.toLinearEquiv.toAddEquiv

theorem hurewiczU_apply (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    hurewiczU hX a = hurewiczHomU x (n + 1) a := rfl

theorem hurewiczHomU_bijective (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Function.Bijective (hurewiczHomU x (n + 1)) :=
  (hurewiczU hX).bijective

end StableAdams.ArithmeticFractureSquare.AbelianPresentation
