module

public import StableAdams.AlgebraicTopology.Postnikov.ConnectedCover
public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.PathPullback
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.Hurewicz.Cubical.BasepointChange
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.CycleLiftTransport
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RealizedHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivial monodromy on `H_n(Z⟨n⟩; R)`

The monodromy of
the fibration `Z⟨n⟩ → M_u → P_{n-1}` on the fibre homology `H_n(Z⟨n⟩; R)` is trivial. The
monodromy is the path monodromy `SerreSingularTransport.monodromy R n p γ` (the one entering the
Serre spectral sequence; its triviality is the hypothesis `htriv` of
`SerreSS.serreSecondPageConstant`).

Generic part, for a Serre and Hurewicz fibration `p : E ⟶ B` and a loop `γ` at `b`:

* `transportMap p γ L`: the fibre transport `φ : p⁻¹(b) → p⁻¹(b)` given by a lift `L` of the
  homotopy `(c, s) ↦ γ s` starting at the inclusion;
* `monodromy_hom_eq_nH_transport`: the path monodromy is `H_n(Sing φ)` (the lift is a homotopy
  `j₀ ≃ j₁ ∘ φ` into the topological pullback over `γ`, `SerreSingularTransport.TopPullback`,
  and realized singular cylinders identify the two ends on normalized homology);
* `loopAct_transport_eq`: for a path `ρ` in the fibre from `φ(c₀)` back to `c₀`, the fibre
  transport `loopAct` of `π₁` of the total space along the loop `(track of c₀) * ρ` sends `[g]`
  to the basepoint change of `[φ ∘ g]` along `ρ` (gluing the lift with the basepoint-change
  family);
* `monodromy_hom_eq_id_of_loopAct`: if `p⁻¹(b)` is path connected and `(m + 1)`-connected at
  `c₀`, and every total-space loop acts trivially on `π_{m+2}(p⁻¹(b), c₀)`, the monodromy on
  `H_{m+2}(p⁻¹(b); R)` is the identity, for every commutative ring `R` (cubical Hurewicz classes
  of loops span `H^□_{m+2}`, are invariant under basepoint change, and are fixed by `φ`).

Specialization: `monodromy_hom_Cov_eq_id` for `Z⟨n⟩` and simple `Z`.

The Hurewicz classes are used directly with coefficients `R` (their `R`-span is all
of `H_n`, by Eilenberg's retraction with arbitrary coefficients), so flatness of `R` is not needed.
-/

open CategoryTheory Simplicial TauCeti StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport HomotopicalAlgebra SSet.modelCategoryQuillen
  StableAdams.ArithmeticFractureSquare.Telescope
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ConnectedCover

set_option linter.unusedSectionVars false

/-! ### The monodromy is induced by the fibre transport -/

section Transport

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-- The fibre transport `p⁻¹(x) → p⁻¹(y)` along a path `γ`, given by a lift `L` of
`(c, s) ↦ γ s` (the end of the lift). -/
def transportMap {x y : B} (γ : Path x y) (L : C(fiberTop p x × I, E))
    (hL : ∀ c s, p.hom (L (c, s)) = γ s) : fiberTop p x ⟶ fiberTop p y :=
  TopCat.ofHom ⟨fun c => ⟨L (c, 1), Set.mem_singleton_iff.mpr ((hL c 1).trans γ.target)⟩,
    (L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

theorem transportMap_apply_val {x y : B} (γ : Path x y) (L : C(fiberTop p x × I, E))
    (hL : ∀ c s, p.hom (L (c, s)) = γ s) (c : fiberTop p x) :
    (transportMap p γ L hL c).1 = L (c, 1) := rfl

/-- The lift as a homotopy `j₀ ≃ j₁ ∘ φ` into the topological pullback over `γ`. -/
def transportHomotopy {x y : B} (γ : Path x y) (L : C(fiberTop p x × I, E))
    (h0 : ∀ c, L (c, 0) = c.1) (hL : ∀ c s, p.hom (L (c, s)) = γ s) :
    ContinuousMap.Homotopy (topFibreIncl p γ.toContinuousMap 0 γ.source).hom
      (transportMap p γ L hL ≫ topFibreIncl p γ.toContinuousMap 1 γ.target).hom where
  toFun q := ⟨(ULift.up q.1, L (q.2, q.1)), (hL q.2 q.1).symm⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_uliftUp.comp continuous_fst).prodMk
    (L.continuous.comp (continuous_snd.prodMk continuous_fst))) _
  map_zero_left c := Subtype.ext (Prod.ext rfl (h0 c))
  map_one_left _ := rfl

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **The path monodromy is induced by the fibre transport**: `monodromy γ = H_n(Sing φ)`. -/
theorem monodromy_hom_eq_nH_transport [Fibration (TopCat.toSSet.map p)] {x y : B}
    (γ : Path x y) (L : C(fiberTop p x × I, E)) (h0 : ∀ c, L (c, 0) = c.1)
    (hL : ∀ c s, p.hom (L (c, s)) = γ s) :
    (monodromy R n p γ).hom = nH R n (TopCat.toSSet.map (transportMap p γ L hL)) := by
  rw [monodromy_hom_eq_topPullback_span]
  have h := CycleLift.nH_ι₀_comp_eq R n
    (SingRealHomotopy.cylMap (transportHomotopy p γ L h0 hL))
  rw [SingRealHomotopy.ι₀_cylMap, SingRealHomotopy.ι₁_cylMap, Functor.map_comp, nH_comp] at h
  rw [h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Transport

/-! ### The fibre transport and the loop action -/

section LoopAct

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- The loop of `E` at `e` traced by a path. -/
def loopOfPath {e : E} (ω : Path e e) : Ω^ (Fin 1) E e := (genLoopEquivOfUnique (Fin 1)).symm ω

theorem lp_loopOfPath {e : E} (ω : Path e e) (t : I) : lp (loopOfPath ω) t = ω t := rfl

/-- The fibre transport `c ↦ L (c, 1)` of a lift `L` of `(c, s) ↦ γ s` over a loop `γ` at `b`. -/
def fiberTransport {b : B} (γ : Path b b) (L : C(fiber p b × I, E))
    (hL : ∀ c s, p (L (c, s)) = γ s) : C(fiber p b, fiber p b) :=
  ⟨fun c => ⟨L (c, 1), (hL c 1).trans γ.target⟩,
    (L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- **The loop action along `(track of c₀) * ρ` is the basepoint change of the transport**:
`loopAct [δ * ρ] [g] = ρ_* [φ ∘ g]`, where `δ s = L (c₀, s)` and `ρ` is a path in the fibre
from `φ c₀` to `c₀`. -/
theorem loopAct_transport_eq (hp : IsSerreFibration p) {b : B} (γ : Path b b)
    (L : C(fiber p b × I, E)) (h0 : ∀ c, L (c, 0) = c.1) (hL : ∀ c s, p (L (c, s)) = γ s)
    (c₀ : fiber p b) (ρ : Path (fiberTransport γ L hL c₀) c₀) {n : ℕ}
    (g : Ω^ (Fin n) (fiber p b) c₀) {N : C(Cube n × I, fiber p b)}
    (hN : IsPathLift ρ (fun z => GenLoop.map (fiberTransport γ L hL) rfl g z) N) :
    loopAct hp c₀ n
        ⟦loopOfPath ((⟨⟨fun s => L (c₀, s), L.continuous.comp (continuous_const.prodMk
          continuous_id)⟩, h0 c₀, rfl⟩ : Path c₀.1 (fiberTransport γ L hL c₀).1).trans
          (ρ.map continuous_subtype_val))⟧ ⟦g⟧ =
      ⟦pathEnd ρ hN⟧ := by
  let δ : Path c₀.1 (fiberTransport γ L hL c₀).1 :=
    ⟨⟨fun s => L (c₀, s), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, h0 c₀, rfl⟩
  let P₁ : ∀ y : Cube n, Path (g y).1 (fiberTransport γ L hL (g y)).1 := fun y =>
    ⟨⟨fun s => L (g y, s), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h0 (g y), rfl⟩
  let P₂ : ∀ y : Cube n, Path (fiberTransport γ L hL (g y)).1 (pathEnd ρ hN y).1 := fun y =>
    ⟨⟨fun s => (N (y, s)).1, continuous_subtype_val.comp
      (N.continuous.comp (continuous_const.prodMk continuous_id))⟩,
      congrArg Subtype.val (hN.1 y), rfl⟩
  have hP₁ : Continuous ↿P₁ := L.continuous.comp
    ((g.1.continuous.comp continuous_fst).prodMk continuous_snd)
  have hP₂ : Continuous ↿P₂ := continuous_subtype_val.comp N.continuous
  let M : C(Cube n × I, E) :=
    ⟨fun q => ((P₁ q.1).trans (P₂ q.1)) q.2, Path.trans_continuous_family P₁ hP₁ P₂ hP₂⟩
  have hM : IsLoopLift p (loopOfPath (δ.trans (ρ.map continuous_subtype_val)))
      (fun y => (g y).1) M := by
    refine ⟨fun y => Path.source ((P₁ y).trans (P₂ y)), fun y hy t => ?_, fun y t => ?_⟩
    · have hg : g y = c₀ := GenLoop.boundary g y hy
      change ((P₁ y).trans (P₂ y)) t = (δ.trans (ρ.map continuous_subtype_val)) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · change L (g y, _) = L (c₀, _)
        rw [hg]
      · change (N (y, _)).1 = (ρ _).1
        rw [hN.2 y hy]
    · change p (((P₁ y).trans (P₂ y)) t) = p ((δ.trans (ρ.map continuous_subtype_val)) t)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · change p (L (g y, _)) = p (L (c₀, _))
        rw [hL, hL]
      · change p (N (y, _)).1 = p (ρ _).1
        rw [(N (y, _)).2, (ρ _).2]
  rw [loopAct_mk hp c₀ _ g hM]
  congr 1
  exact GenLoop.ext _ _ fun y => Subtype.ext (Path.target ((P₁ y).trans (P₂ y)))

end LoopAct

/-! ### Trivial monodromy on the top fibre homology -/

section Trivial

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-- **Trivial monodromy on `H_{m+2}` of an `(m + 1)`-connected fibre** on which every total-space
loop acts trivially (on `π_{m+2}`), for every commutative ring `R`. -/
theorem monodromy_hom_eq_id_of_loopAct (hp : IsSerreFibration p.hom)
    (hH : CompactTest.IsHurewicz.{u} p.hom) {b : B} [PathConnectedSpace (fiber p.hom b)]
    (c₀ : fiber p.hom b) {m : ℕ}
    (hlow : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) (fiber p.hom b) c₀))
    (htriv : ∀ (α : HomotopyGroup (Fin 1) E c₀.1)
      (c : HomotopyGroup (Fin (m + 2)) (fiber p.hom b) c₀), loopAct hp c₀ (m + 2) α c = c)
    (R : Type u) [CommRing R] (γ : Path b b) :
    letI := isKanFibration_toSSet_map p hp
    (monodromy R (m + 2) p γ).hom = 𝟙 _ := by
  have := isKanFibration_toSSet_map p hp
  obtain ⟨L, h0, hL⟩ := hH (fiber p.hom b) (fiberIncl p.hom b)
    ⟨fun q => γ q.2, γ.continuous.comp continuous_snd⟩ (fun c => by
      show γ 0 = p.hom c.1
      rw [γ.source]; exact c.2.symm)
  let L' : C(fiberTop p b × I, E) := L
  have h0' : ∀ c : fiberTop p b, L' (c, 0) = c.1 := h0
  have hL' : ∀ (c : fiberTop p b) s, p.hom (L' (c, s)) = γ s := fun c s => hL (c, s)
  rw [monodromy_hom_eq_nH_transport p R (m + 2) γ L' h0' hL']
  apply nH_toSSet_map_eq_id_of_cubical
  have hφ : ∀ q : Ω^ (Fin (m + 2)) (fiber p.hom b) c₀,
      GenLoop.cubicalHurewicz R (GenLoop.map (fiberTransport γ L hL') rfl q) =
        GenLoop.cubicalHurewicz R q := by
    intro q
    let ρ := (PathConnectedSpace.joined (fiberTransport γ L hL' c₀) c₀).somePath
    obtain ⟨N, hN⟩ := exists_isPathLift ρ (GenLoop.map (fiberTransport γ L hL') rfl q)
    rw [← cubicalHurewicz_pathEnd R ρ _ hN]
    apply GenLoop.cubicalHurewicz_eq_of_homotopic
    exact Quotient.exact ((loopAct_transport_eq hp γ L h0' hL' c₀ ρ q hN).symm.trans
      (htriv _ ⟦q⟧))
  exact homologyMap_cubical_eq_id R hlow (fiberTransport γ L hL') hφ

end Trivial

/-! ### The connected cover -/

section Cover

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a) (k : ℕ)

/-- The endpoint fibration `M_u → P_{n-1}` as a morphism of `TopCat`. -/
abbrev totProjTop : TopCat.of (Tot hZ hab k) ⟶ PostnikovTower.P hZ hab (k + 1) :=
  TopCat.ofHom (totProj hZ hab k)

/-- **The monodromy on `H_n(Z⟨n⟩; R)` is trivial** for simple `Z` and every commutative ring `R`:
every loop `γ` of `P_{n-1}` at the base point acts as the identity on `H_n(Sing Z⟨n⟩; R)`. -/
theorem monodromy_hom_Cov_eq_id
    (hs : ∀ (g : π_ 1 Z z₀) (c : π_ (k + 2) Z z₀), ordAct Z z₀ (k + 2) g c = c)
    (R : Type u) [CommRing R] (γ : Path (PostnikovTower.base hZ hab (k + 1))
      (PostnikovTower.base hZ hab (k + 1))) :
    letI := isKanFibration_toSSet_map (totProjTop hZ hab k) (isSerreFibration_totProj hZ hab k)
    (monodromy R (k + 2) (totProjTop hZ hab k) γ).hom = 𝟙 _ :=
  haveI := pathConnectedSpace_Cov hZ hab k
  monodromy_hom_eq_id_of_loopAct (totProjTop hZ hab k) (isSerreFibration_totProj hZ hab k)
    (isHurewicz_totProj hZ hab k) (covBase hZ hab k)
    (fun i hi => subsingleton_homotopyGroup_Cov_lt hZ hab k _ i hi)
    (loopAct_eq_self hZ hab k hs) R γ

end Cover

end StableAdams.ArithmeticFractureSquare.ConnectedCover
