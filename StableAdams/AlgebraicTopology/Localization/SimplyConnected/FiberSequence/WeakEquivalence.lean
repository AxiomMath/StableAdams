module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.Comparison
import all Mathlib.Basic.Real.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.FiveLemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalence
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Unit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `c : L_S F → hofib(L_S p)` is a weak equivalence

Notation: `p : E → B` and
`j : F → E` pointed with `p j = 0` strictly, `F`, `E`, `B` pointed simply connected, well-pointed
spaces of pointed CW type, and `F → hofib(p)` a weak equivalence
(`F → E → B` is a homotopy fiber sequence with strict zero composite; for a Serre fibration whose
fiber is `F` this is `isCubicalWeakEquivalence_fiberComparison_of_serre`).

We work with the mapping-path models `Φ₀ = p_p⁻¹(b₀) ≅ hofib(p)` and `Φ = p_{L p}⁻¹(b₀) ≅ hofib(L p)`
of the `Serre` interface, and the unit square `Ψ : Φ₀ → Φ` induced by `(η_E, η_B)`.

* `Φ` is simply connected (`simplyConnectedSpace_fiber`): path connected because `L_S E`, `L_S B`
  are simply connected (`Serre.mappingPathFiber_simple`), and `π₁ Φ = 0` because
  `π₂(L_S E) → π₂(L_S B)` is surjective: `π₂E → π₂B` is surjective since `π₁F = 0`, and this is
  carried to `L_S` by exact scalar extension and the unit isomorphisms.
* `π_n Φ` is `S`-local for `n ≥ 2` (`isLocalMul_fiber`, closure under extensions in the exact
  sequence).
* `R ⊗ Ψ_*` is bijective on `π_n`, `n ≥ 2` (the tensored five lemma), so from the unit square
  `c ∘ η_F = Ψ ∘ c₀` and the unit isomorphism for `F`, `R ⊗ c_*` is bijective; both ends being
  local, `c_*` is bijective (`bijective_of_bijective_tens`).
* Simple connectivity of both ends gives the weak equivalence
  (`StrictLocalizationHomotopy.isCubicalWeakEquivalence_of_simplyConnected`).

Instead of identifying the extension `π_nF ⊗ R → π_nH` and
factoring it through `θ_{F,n}`, the argument tensors the unit square and descends along the
locality of both ends (`mu_natural`).
-/

open TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

variable (S : Submonoid ℤ)

/-! ### Basepoint-flexible forms of the inputs -/

/-- `π_{k+2}(L_S X, x)` is `S`-local at every point equal to the basepoint. -/
theorem isLocalMul_LS (X : PtSp.{u}) (x : LS.{u} S X) (hx : x = lsBase.{u} S X) (k : ℕ) :
    IsLocalMul S (HomotopyGroup (Fin (k + 2)) (LS.{u} S X) x) := by
  subst hx
  exact (isLocalMul_iff S _).2 (StrictLocalizationHomotopy.isLocal_pi.{u} S X k)

/-- `R ⊗ η_*` is bijective on `π_{k+2}(X, x)` at every point equal to the basepoint, for `X`
pointed simply connected, well-pointed, of pointed CW type (`simply_connected_r_homology_homotopy_comparison` applied to `η_X`). -/
theorem bijective_tens_eta (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (x : X.carrier) (hx : x = X.base) (k : ℕ) :
    Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (eta.{u} S X)
      (rfl : eta.{u} S X x = eta.{u} S X x))) := by
  subst hx
  obtain ⟨-, ⟨h2, -⟩, -, h4, -⟩ :=
    StrictLocalization.strict_localization_unit_properties.{u} S X hX hXc
  have := StrictLocalization.simplyConnectedSpace_LS.{u} S X
  exact SimplyConnectedRComparison.simply_connected_r_homology_homotopy_comparison S
    (eta.{u} S X) X.base (lsBase.{u} S X) (eta_base.{u} S X) hXc h2 h4 k

/-- `R ⊗ g_*` is bijective for a cubical weak equivalence `g`. -/
theorem bijective_tens_of_weq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (g : C(A, B))
    (hg : IsCubicalWeakEquivalence g) (a : A) (k : ℕ) :
    Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) g
      (rfl : g a = g a))) :=
  bijective_tens S _ (hg.2.2 (k + 2) a)

theorem subsingleton_of_surjective {α β : Type*} [Subsingleton α] {f : α → β}
    (hf : Function.Surjective f) : Subsingleton β :=
  ⟨fun a b => by
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    rw [Subsingleton.elim x y]⟩

/-! ### The mapping-path models and the unit square -/

section Main

variable {F E B : PtSp.{u}} (j : PtHom F E) (p : PtHom E B)
  (hpj : PtHom.comp p j = PtHom.zero F B)

/-- `F → Φ₀ = p_p⁻¹(b₀)`, the comparison read in the mapping-path fiber. -/
abbrev fibCmp₀ : C(F.carrier, fiber (endpointMap p.toFun) B.base) :=
  (endpointFiberHomeomorph p.toFun B.base : C(_, _)).comp (fiberComparison j p hpj)

/-- `L_S F → Φ = p_{L p}⁻¹(b₀)`, the comparison `c` read in the mapping-path fiber. -/
abbrev fibCmp : C(LS.{u} S F, fiber (endpointMap (lsMap.{u} S p)) (lsBase.{u} S B)) :=
  (endpointFiberHomeomorph (lsMap.{u} S p) (lsBase.{u} S B) : C(_, _)).comp
    (comparison j p S hpj)

/-- The map of mapping-path spaces `M_p → M_{L p}` induced by the unit square. -/
abbrev unitTot : C(mappingPath p.toFun, mappingPath (lsMap.{u} S p)) :=
  mappingPathMap (eta.{u} S E) (eta.{u} S B) (lsMap_comp_eta.{u} S p)

/-- The map of mapping-path fibers `Φ₀ → Φ` induced by the unit square. -/
abbrev unitFib : C(fiber (endpointMap p.toFun) B.base,
    fiber (endpointMap (lsMap.{u} S p)) (lsBase.{u} S B)) :=
  mappingPathFiberMap (eta.{u} S E) (eta.{u} S B) (lsMap_comp_eta.{u} S p) B.base

variable [SimplyConnectedSpace F.carrier] [SimplyConnectedSpace E.carrier]
  [SimplyConnectedSpace B.carrier]

set_option linter.unusedSectionVars false

/-- `R ⊗ -` of `M_p → M_{L p}` is bijective on `π_{k+2}` at every point over a point equal to the
basepoint. -/
theorem bijective_tens_unitTot (hE : IsClosedHEP.{u} ({E.base} : Set E.carrier))
    (hEc : HasPointedCWType E.carrier E.base) (q : mappingPath p.toFun) (hq : q.1.1 = E.base)
    (k : ℕ) :
    Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (unitTot S p)
      (rfl : unitTot S p q = unitTot S p q))) := by
  have hM : (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (mappingPathPr (lsMap.{u} S p))
      (rfl : mappingPathPr (lsMap.{u} S p) (unitTot S p q) =
        mappingPathPr (lsMap.{u} S p) (unitTot S p q))).comp
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (unitTot S p)
        (rfl : unitTot S p q = unitTot S p q)) =
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (eta.{u} S E)
        (rfl : eta.{u} S E q.1.1 = eta.{u} S E q.1.1)).comp
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (mappingPathPr p.toFun)
        (rfl : mappingPathPr p.toFun q = mappingPathPr p.toFun q)) :=
    MonoidHom.ext fun x => by
      induction x using Quotient.inductionOn
      rfl
  have key := congrArg DFunLike.coe (tens_square S hM)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at key
  refine (Function.Bijective.of_comp_iff' (bijective_tens_of_weq S _
    (isCubicalWeakEquivalence_mappingPathPr (lsMap.{u} S p)) _ k) _).1 ?_
  rw [key]
  exact (bijective_tens_eta S E hE hEc q.1.1 hq k).comp
    (bijective_tens_of_weq S _ (isCubicalWeakEquivalence_mappingPathPr p.toFun) q k)

/-- `π_{k+2}` of `M_{L p}` is `S`-local at every point over a point equal to the basepoint. -/
theorem isLocalMul_mappingPath (q : mappingPath (lsMap.{u} S p)) (hq : q.1.1 = lsBase.{u} S E)
    (k : ℕ) : IsLocalMul S (HomotopyGroup (Fin (k + 2)) (mappingPath (lsMap.{u} S p)) q) :=
  IsLocalMul.of_bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
    (mappingPathPr (lsMap.{u} S p)) (rfl : mappingPathPr (lsMap.{u} S p) q = q.1.1))
    ((isCubicalWeakEquivalence_mappingPathPr (lsMap.{u} S p)).2.2 (k + 2) q)
    (isLocalMul_LS S E q.1.1 hq k)

/-- The point of `Φ` over which everything is computed: the image of the basepoint of `F`. -/
abbrev fibPt : fiber (endpointMap (lsMap.{u} S p)) (lsBase.{u} S B) :=
  unitFib S p (fibCmp₀ j p hpj F.base)

theorem fibPt_fst : (fibPt S j p hpj).1.1.1 = lsBase.{u} S E :=
  congrArg (eta.{u} S E) j.map_base

/-- **`π_{k+2} hofib(L_S p)` is `S`-local** (`k ≥ 0`). -/
theorem isLocalMul_fibPt (k : ℕ) :
    IsLocalMul S (HomotopyGroup (Fin (k + 2)) (fiber (endpointMap (lsMap.{u} S p)) (lsBase.{u} S B))
      (fibPt S j p hpj)) :=
  isLocalMul_fiber (fibPt S j p hpj) (isSerreFibration_endpointMap (lsMap.{u} S p)) S k
    (isLocalMul_mappingPath S p _ (fibPt_fst S j p hpj) (k + 1))
    (isLocalMul_LS S B _ rfl (k + 1))
    (isLocalMul_mappingPath S p _ (fibPt_fst S j p hpj) k)
    (isLocalMul_LS S B _ rfl k)

variable (hF : IsClosedHEP.{u} ({F.base} : Set F.carrier))
  (hFc : HasPointedCWType F.carrier F.base) (hE : IsClosedHEP.{u} ({E.base} : Set E.carrier))
  (hEc : HasPointedCWType E.carrier E.base) (hB : IsClosedHEP.{u} ({B.base} : Set B.carrier))
  (hBc : HasPointedCWType B.carrier B.base)

include hE hEc hB hBc in
/-- **The tensored five lemma for the unit square**: `R ⊗ Ψ_*` is bijective on `π_{k+2}`. -/
theorem bijective_tens_unitFib (k : ℕ) :
    Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (unitFib S p)
      (rfl : unitFib S p (fibCmp₀ j p hpj F.base) = unitFib S p (fibCmp₀ j p hpj F.base)))) :=
  bijective_tens_fiberMapOver S (isSerreFibration_endpointMap p.toFun)
    (isSerreFibration_endpointMap (lsMap.{u} S p)) (unitTot S p) (eta.{u} S B)
    (endpointMap_mappingPathMap _ _ _) (fibCmp₀ j p hpj F.base) k
    (bijective_tens_unitTot S p hE hEc _ j.map_base (k + 1))
    (bijective_tens_eta S B hB hBc B.base rfl (k + 1))
    (bijective_tens_unitTot S p hE hEc _ j.map_base k)
    (bijective_tens_eta S B hB hBc B.base rfl k)

variable (hfib : IsCubicalWeakEquivalence (fiberComparison j p hpj))

include hfib in
theorem isCubicalWeakEquivalence_fibCmp₀ : IsCubicalWeakEquivalence (fibCmp₀ j p hpj) :=
  (isCubicalWeakEquivalence_homeomorph _).comp hfib

include hfib hE hEc hB hBc in
/-- **`π₂(L_S E) → π₂(L_S B)` is surjective**, read at the point `fibPt` of `M_{L p}`. -/
theorem surjective_proj_two :
    Function.Surjective (projHom (fibPt S j p hpj) 1) := by
  set e₀ := fibCmp₀ j p hpj F.base
  have hw := isCubicalWeakEquivalence_fibCmp₀ j p hpj hfib
  -- `π₁ Φ₀ = 0`
  have : Subsingleton (HomotopyGroup (Fin 1) F.carrier F.base) :=
    SphereDegreeGen.subsingleton_pi1_of_simplyConnected F.base
  have h1 : Subsingleton (HomotopyGroup (Fin 1) (fiber (endpointMap p.toFun) B.base) e₀) :=
    subsingleton_of_surjective (hw.2.2 1 F.base).2
  -- `π₂E → π₂B` is surjective (exactness at `π₂ B`)
  have hs₀ : Function.Surjective (projHom e₀ 1) := fun y =>
    ((mulExact_proj_boundary e₀ (isSerreFibration_endpointMap p.toFun) 0) y).1
      (Subsingleton.elim _ _)
  -- the unit square on `π₂` of total spaces and bases
  have hc : (projHom (fibPt S j p hpj) 1).comp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin 2)
      (unitTot S p) (rfl : unitTot S p e₀.1 = (fibPt S j p hpj).1)) =
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin 2) (eta.{u} S B)
        (rfl : eta.{u} S B B.base = eta.{u} S B B.base)).comp (projHom e₀ 1) :=
    MonoidHom.ext fun α => map_proj_over (unitTot S p) (eta.{u} S B)
      (endpointMap_mappingPathMap _ _ _) e₀ 2 α
  have key := congrArg DFunLike.coe (tens_square S hc)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at key
  have ht : Function.Surjective (tens S (projHom (fibPt S j p hpj) 1)) := by
    have hs := (bijective_tens_eta S B hB hBc B.base rfl 0).2.comp (surjective_tens S _ hs₀)
    exact ((congrArg Function.Surjective key).mpr hs).of_comp
  exact surjective_of_surjective_tens (isLocalMul_mappingPath S p _ (fibPt_fst S j p hpj) 0)
    (isLocalMul_LS S B _ rfl 0) _ ht

include hfib hE hEc hB hBc in
/-- **`hofib(L_S p)` is simply connected** (in its mapping-path model). -/
theorem simplyConnectedSpace_fiber :
    SimplyConnectedSpace (fiber (endpointMap (lsMap.{u} S p)) (lsBase.{u} S B)) := by
  have := StrictLocalization.simplyConnectedSpace_LS.{u} S E
  have := StrictLocalization.simplyConnectedSpace_LS.{u} S B
  have hX : ∀ x : LS.{u} S E, Subsingleton (HomotopyGroup (Fin 1) (LS.{u} S E) x) :=
    fun x => SphereDegreeGen.subsingleton_pi1_of_simplyConnected x
  have hY : ∀ y : LS.{u} S B, Subsingleton (HomotopyGroup (Fin 1) (LS.{u} S B) y) :=
    fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y
  have hpc := (mappingPathFiber_simple (lsMap.{u} S p) hX hY (lsBase.{u} S B)).1
  have hinj : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1)
      (endpointMap (lsMap.{u} S p)) (fiber_spec (fibPt S j p hpj))) := by
    have := subsingleton_pi1_mappingPath (lsMap.{u} S p) hX (fibPt S j p hpj).1
    exact Function.injective_of_subsingleton _
  have h1 := PostnikovFibers.subsingleton_fiber_of_injective_of_surjective
    (isSerreFibration_endpointMap (lsMap.{u} S p)) (fibPt S j p hpj) 1 hinj
    (surjective_proj_two S j p hpj hE hEc hB hBc hfib)
  exact SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun x =>
    PostnikovFibers.subsingleton_homotopyGroup_of_joined
      (PathConnectedSpace.joined (fibPt S j p hpj) x) 1 h1

include hfib hF hFc hE hEc hB hBc in
/-- **`c_*` is bijective on `π_{k+2}`** at the basepoint. -/
theorem bijective_fibCmp (k : ℕ) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (fibCmp S j p hpj)
      (rfl : fibCmp S j p hpj (lsBase.{u} S F) = fibCmp S j p hpj (lsBase.{u} S F))) := by
  let α := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (fibCmp S j p hpj)
    (rfl : fibCmp S j p hpj (lsBase.{u} S F) = fibCmp S j p hpj (lsBase.{u} S F))
  let β := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (eta.{u} S F)
    (rfl : eta.{u} S F F.base = eta.{u} S F F.base)
  let γ := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (fibCmp₀ j p hpj)
    (rfl : fibCmp₀ j p hpj F.base = fibCmp₀ j p hpj F.base)
  let δ := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (unitFib S p)
    (rfl : unitFib S p (fibCmp₀ j p hpj F.base) = unitFib S p (fibCmp₀ j p hpj F.base))
  have hsq : α.comp β = δ.comp γ := MonoidHom.ext fun x => by
    induction x using Quotient.inductionOn
    rfl
  have key := congrArg DFunLike.coe (tens_square S hsq)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at key
  have hβ : Function.Bijective (tens S β) := bijective_tens_eta S F hF hFc F.base rfl k
  have hγ : Function.Bijective (tens S γ) :=
    bijective_tens_of_weq S _ (isCubicalWeakEquivalence_fibCmp₀ j p hpj hfib) F.base k
  have hδ : Function.Bijective (tens S δ) := bijective_tens_unitFib S j p hpj hE hEc hB hBc k
  have hα : Function.Bijective (tens S α) := by
    exact (Function.Bijective.of_comp_iff _ hβ).1 ((congrArg Function.Bijective key).mpr (hδ.comp hγ))
  exact bijective_of_bijective_tens (isLocalMul_LS S F _ rfl k) (isLocalMul_fibPt S j p hpj k)
    α hα

include hfib hF hFc hE hEc hB hBc in
/-- **`c` is a weak equivalence**, in the mapping-path model of `hofib(L_S p)`. -/
theorem isCubicalWeakEquivalence_fibCmp : IsCubicalWeakEquivalence (fibCmp S j p hpj) := by
  have := StrictLocalization.simplyConnectedSpace_LS.{u} S F
  have := simplyConnectedSpace_fiber S j p hpj hE hEc hB hBc hfib
  exact StrictLocalizationHomotopy.isCubicalWeakEquivalence_of_simplyConnected _ (lsBase.{u} S F)
    fun k => bijective_fibCmp S j p hpj hF hFc hE hEc hB hBc hfib k

include hfib hF hFc hE hEc hB hBc in
/-- **`c : L_S F → hofib(L_S p)` is a weak equivalence.** -/
theorem isCubicalWeakEquivalence_comparison :
    IsCubicalWeakEquivalence (comparison j p S hpj) := by
  have h : comparison j p S hpj =
      ((endpointFiberHomeomorph (lsMap.{u} S p) (lsBase.{u} S B)).symm : C(_, _)).comp
        (fibCmp S j p hpj) := ContinuousMap.ext fun _ => rfl
  rw [h]
  exact (isCubicalWeakEquivalence_homeomorph _).comp
    (isCubicalWeakEquivalence_fibCmp S j p hpj hF hFc hE hEc hB hBc hfib)

end Main

/-! ### Serre fibrations -/

section Serre

variable {F E B : PtSp.{u}} (j : PtHom F E) (p : PtHom E B)

/-- **For a Serre fibration the fiber is a homotopy fiber**: if `p` is a Serre fibration and
`j : F → p⁻¹(b₀)` (the corestriction of `j`) is a weak equivalence, e.g. a homeomorphism, then
`F → hofib(p)`, `z ↦ (j z, const)`, is a weak equivalence. -/
theorem isCubicalWeakEquivalence_fiberComparison_of_serre (hpj : PtHom.comp p j = PtHom.zero F B)
    (hp : IsSerreFibration p.toFun)
    (hj : IsCubicalWeakEquivalence (toFiber (p := p.toFun) B.base j.toFun
      (map_map_eq_base j p hpj))) :
    IsCubicalWeakEquivalence (fiberComparison j p hpj) := by
  have hsq : (endpointMap p.toFun).comp (mappingPathConst p.toFun) =
      (ContinuousMap.id B.carrier).comp p.toFun := rfl
  have h : fiberComparison j p hpj =
      ((endpointFiberHomeomorph p.toFun B.base).symm :
        C(fiber (endpointMap p.toFun) B.base, pathFiber p.toFun B.base)).comp
        ((fiberMapOver (mappingPathConst p.toFun) (ContinuousMap.id B.carrier) hsq B.base).comp
          (toFiber (p := p.toFun) B.base j.toFun (map_map_eq_base j p hpj))) :=
    ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl
      (ContinuousMap.ext fun _ => (map_map_eq_base j p hpj z).symm))
  rw [h]
  exact (isCubicalWeakEquivalence_homeomorph _).comp
    ((isCubicalWeakEquivalence_fiberMapOver hp (isSerreFibration_endpointMap p.toFun) _ _ hsq
      (isCubicalWeakEquivalence_mappingPathConst p.toFun)
      (isCubicalWeakEquivalence_id B.carrier) B.base).comp hj)

end Serre

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
