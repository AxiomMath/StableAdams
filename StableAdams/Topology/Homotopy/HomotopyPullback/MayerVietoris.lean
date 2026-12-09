module

public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.FiveLemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of a homotopy pullback

Topological input of `proof-arithmetic-fracture-nilpotent-spaces`: the Mayer–Vietoris behaviour of
the homotopy groups of a homotopy pullback, derived from a map of Serre fibrations which is a weak
equivalence on fibers (Barratt–Whitehead ladder), with Mathlib's cubical homotopy groups.

For a commuting square of Serre fibrations `q : P → C`, `p : E → B`, `s : P → E`, `l : C → B`,
`p s = l q`, whose fiber map `q⁻¹(c₀) → p⁻¹(l c₀)` is bijective on homotopy groups:

* `ladder_injective`: if `π_{m+2} E × π_{m+2} C → π_{m+2} B`, `(x, y) ↦ p_* x · l_* y`, is
  surjective, then `(s_*, q_*) : π_{m+1} P → π_{m+1} E × π_{m+1} C` has trivial kernel;
* `ladder_pullback`: every pair `(x, y)` with `p_* x = l_* y` in `π_{m+1} B` lifts to `π_{m+1} P`.

The homotopy pullback of `r : Y → B ← C : l` is `hoPullback r l = C ×_B M_r` (`M_r` the
mapping-path space of `r`, `B` the target of its endpoint fibration), with the Serre fibration
`hoPullback r l → C` and the projection to `M_r ≃ Y`.
-/

open scoped unitInterval Topology Topology.Homotopy
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u₁ u₂ u₃ u₄

namespace StableAdams.ArithmeticFractureSquare.ArithmeticFracture

section Ladder

variable {P : Type u₁} {C : Type u₂} {E : Type u₃} {B : Type u₄} [TopologicalSpace P]
  [TopologicalSpace C] [TopologicalSpace E] [TopologicalSpace B] {q : C(P, C)} {p : C(E, B)}
  (s : C(P, E)) (l : C(C, B)) (hsq : p.comp s = l.comp q) (hq : IsSerreFibration q)
  (hp : IsSerreFibration p) {c₀ : C} (e : fiber q c₀)

/-- `s_*` on `π_n` at the basepoint `e`. -/
abbrev sHom (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) P e.1 →* HomotopyGroup (Fin (n + 1)) E (fiberMapOver s l hsq c₀ e).1 :=
  StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom s rfl

/-- `l_*` on `π_n`. -/
abbrev lHom (n : ℕ) : HomotopyGroup (Fin (n + 1)) C c₀ →* HomotopyGroup (Fin (n + 1)) B (l c₀) :=
  StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl

/-- The fiber map on `π_n`. -/
abbrev fHom (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (fiber q c₀) e →*
      HomotopyGroup (Fin (n + 1)) (fiber p (l c₀)) (fiberMapOver s l hsq c₀ e) :=
  StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (fiberMapOver s l hsq c₀) rfl

theorem incl_fHom (n : ℕ) (x : HomotopyGroup (Fin (n + 1)) (fiber q c₀) e) :
    inclHom (fiberMapOver s l hsq c₀ e) n (fHom s l hsq e n x) = sHom s l hsq e n (inclHom e n x) :=
  map_fiberIncl_over s l hsq e (n + 1) x

theorem proj_sHom (n : ℕ) (x : HomotopyGroup (Fin (n + 1)) P e.1) :
    projHom (fiberMapOver s l hsq c₀ e) n (sHom s l hsq e n x) = lHom l n (projHom e n x) :=
  map_proj_over s l hsq e (n + 1) x

include hq hp in
/-- **Injectivity in the Mayer–Vietoris ladder.** -/
theorem ladder_injective (m : ℕ)
    (hF : Function.Injective (fHom s l hsq e m))
    (hsurj : ∀ w : HomotopyGroup (Fin (m + 2)) B (l c₀),
      ∃ (x : HomotopyGroup (Fin (m + 2)) E (fiberMapOver s l hsq c₀ e).1)
        (y : HomotopyGroup (Fin (m + 2)) C c₀),
        w = projHom (fiberMapOver s l hsq c₀ e) (m + 1) x * lHom l (m + 1) y)
    (z : HomotopyGroup (Fin (m + 1)) P e.1) (hs : sHom s l hsq e m z = 1)
    (hqz : projHom e m z = 1) : z = 1 := by
  obtain ⟨φ, rfl⟩ := (mulExact_incl_proj e hq m z).1 hqz
  have h1 : inclHom (fiberMapOver s l hsq c₀ e) m (fHom s l hsq e m φ) = 1 := by rw [incl_fHom]; exact hs
  obtain ⟨w, hw⟩ := (mulExact_boundary_incl (fiberMapOver s l hsq c₀ e) hp m _).1 h1
  obtain ⟨x, y, rfl⟩ := hsurj w
  have hx : fibBoundaryHom hp (fiberMapOver s l hsq c₀ e) m (projHom (fiberMapOver s l hsq c₀ e) (m + 1) x) = 1 :=
    (mulExact_proj_boundary (fiberMapOver s l hsq c₀ e) hp m _).2 ⟨x, rfl⟩
  have hy : fibBoundaryHom hp (fiberMapOver s l hsq c₀ e) m (lHom l (m + 1) y) =
      fHom s l hsq e m (fibBoundaryHom hq e m y) :=
    DFunLike.congr_fun (fibBoundaryHom_over s l hsq hq hp e m) y
  rw [map_mul, hx, one_mul, hy] at hw
  have := hF hw
  rw [← this]
  exact (mulExact_boundary_incl e hq m _).2 ⟨y, rfl⟩

include hq hp in
/-- **The pullback property in the Mayer–Vietoris ladder.** -/
theorem ladder_pullback (m : ℕ)
    (hF0 : Function.Injective
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) (fiberMapOver s l hsq c₀) (rfl :
        fiberMapOver s l hsq c₀ e = fiberMapOver s l hsq c₀ e)))
    (hF1 : Function.Surjective (fHom s l hsq e m))
    (x : HomotopyGroup (Fin (m + 1)) E (fiberMapOver s l hsq c₀ e).1)
    (y : HomotopyGroup (Fin (m + 1)) C c₀)
    (hxy : projHom (fiberMapOver s l hsq c₀ e) m x = lHom l m y) :
    ∃ z : HomotopyGroup (Fin (m + 1)) P e.1, sHom s l hsq e m z = x ∧ projHom e m z = y := by
  -- `∂ y` vanishes
  have hb : fibBoundary hq e m y = ⟦GenLoop.const⟧ := by
    apply hF0
    have h1 := fibBoundary_over s l hsq hq hp e m y
    change fibBoundary hp (fiberMapOver s l hsq c₀ e) m (lHom l m y) = _ at h1
    rw [← h1, ← hxy]
    have h2 : (projHom (fiberMapOver s l hsq c₀ e) m x) ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) p
        (fiber_spec (fiberMapOver s l hsq c₀ e))) := ⟨x, rfl⟩
    rw [range_map_eq_fibBoundary_preimage hp (fiberMapOver s l hsq c₀ e) m] at h2
    rw [h2]
    exact (congrArg _ (StableAdams.CubicalRelativeHomotopy.GenLoop.map_const _ _)).symm.trans (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk _ _ _).symm
  have hy : y ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) q (fiber_spec e)) := by
    rw [range_map_eq_fibBoundary_preimage hq e m]; exact hb
  obtain ⟨z₀, hz₀⟩ := hy
  change projHom e m z₀ = y at hz₀
  have hk : projHom (fiberMapOver s l hsq c₀ e) m (x * (sHom s l hsq e m z₀)⁻¹) = 1 := by
    rw [map_mul, map_inv, proj_sHom, hz₀, hxy, mul_inv_cancel]
  obtain ⟨φ', hφ'⟩ := (mulExact_incl_proj (fiberMapOver s l hsq c₀ e) hp m _).1 hk
  obtain ⟨φ, rfl⟩ := hF1 φ'
  refine ⟨inclHom e m φ * z₀, ?_, ?_⟩
  · rw [map_mul, ← incl_fHom, hφ', inv_mul_cancel_right]
  · rw [map_mul, (mulExact_incl_proj e hq m _).2 ⟨φ, rfl⟩, one_mul, hz₀]

end Ladder

/-! ### The homotopy pullback -/

section HoPullback

variable {Y : Type u₁} {B : Type u₂} {C : Type u₃} [TopologicalSpace Y] [TopologicalSpace B]
  [TopologicalSpace C]

/-- **The homotopy pullback** `Y ×^h_B C = C ×_B M_r` of `r : Y → B ← C : l`: triples
`(c, y, γ)` with `γ` a path in `B` from `r y` to `l c`. -/
abbrev hoPullback (r : C(Y, B)) (l : C(C, B)) : Set (C × mappingPath r) :=
  pullback l (endpointMap r)

/-- The projection `Y ×^h_B C → C`, a Serre fibration. -/
abbrev hoFst (r : C(Y, B)) (l : C(C, B)) : C(hoPullback r l, C) := pullbackFst l (endpointMap r)

/-- The projection `Y ×^h_B C → M_r`. -/
abbrev hoSnd (r : C(Y, B)) (l : C(C, B)) : C(hoPullback r l, mappingPath r) :=
  pullbackSnd l (endpointMap r)

/-- The projection `Y ×^h_B C → Y`. -/
def hoY (r : C(Y, B)) (l : C(C, B)) : C(hoPullback r l, Y) :=
  (mappingPathPr r).comp (hoSnd r l)

theorem isSerreFibration_hoFst (r : C(Y, B)) (l : C(C, B)) : IsSerreFibration (hoFst r l) :=
  isSerreFibration_pullback_endpointMap r l

/-- A point of the homotopy pullback from a strictly commuting pair: `(c, y, const)`. -/
def hoPoint (r : C(Y, B)) (l : C(C, B)) (c : C) (y : Y) (h : r y = l c) : hoPullback r l :=
  ⟨(c, mappingPathConst r y), h.symm⟩

/-- The canonical map into the homotopy pullback from a strictly commuting square
`r ∘ a = l ∘ b` (`a : X → Y`, `b : X → C`): `x ↦ (b x, a x, const)`. -/
def hoLift {X : Type*} [TopologicalSpace X] (r : C(Y, B)) (l : C(C, B)) (a : C(X, Y)) (b : C(X, C))
    (h : r.comp a = l.comp b) : C(X, hoPullback r l) :=
  ⟨fun x => hoPoint r l (b x) (a x) (DFunLike.congr_fun h x), by
    refine Continuous.subtype_mk ?_ _
    exact (b.continuous).prodMk ((mappingPathConst r).continuous.comp a.continuous)⟩

@[simp]
theorem hoFst_hoLift {X : Type*} [TopologicalSpace X] (r : C(Y, B)) (l : C(C, B)) (a : C(X, Y))
    (b : C(X, C)) (h : r.comp a = l.comp b) : (hoFst r l).comp (hoLift r l a b h) = b := rfl

@[simp]
theorem hoSnd_hoLift {X : Type*} [TopologicalSpace X] (r : C(Y, B)) (l : C(C, B)) (a : C(X, Y))
    (b : C(X, C)) (h : r.comp a = l.comp b) :
    (hoSnd r l).comp (hoLift r l a b h) = (mappingPathConst r).comp a := rfl

@[simp]
theorem hoY_hoLift {X : Type*} [TopologicalSpace X] (r : C(Y, B)) (l : C(C, B)) (a : C(X, Y))
    (b : C(X, C)) (h : r.comp a = l.comp b) : (hoY r l).comp (hoLift r l a b h) = a := rfl

/-- Strict naturality of `hoLift` in the source. -/
theorem hoLift_comp {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] (r : C(Y, B))
    (l : C(C, B)) (a : C(X, Y)) (b : C(X, C)) (h : r.comp a = l.comp b) (f : C(X', X)) :
    (hoLift r l a b h).comp f = hoLift r l (a.comp f) (b.comp f)
      (by rw [← ContinuousMap.comp_assoc, h, ContinuousMap.comp_assoc]) := rfl

theorem isCubicalWeakEquivalence_fiberMap_ho (r : C(Y, B)) (l : C(C, B)) (c : C) :
    IsCubicalWeakEquivalence (fiberMapOver (hoSnd r l) l (pullback_square l (endpointMap r)) c) :=
  isCubicalWeakEquivalence_fiberMapOver_pullbackSnd l (endpointMap r) c

/-! ### Homotopy groups of `Y ×^h_B C` at a strict point -/

section Groups

variable (r : C(Y, B)) (l : C(C, B)) {y₀ : Y} {c₀ : C} (h₀ : r y₀ = l c₀)

/-- The basepoint of the fiber of `hoFst` over `c₀`. -/
def hoFiberPt : fiber (hoFst r l) c₀ := ⟨hoPoint r l c₀ y₀ h₀, rfl⟩

theorem endpoint_const (n : ℕ) (h : endpointMap r (mappingPathConst r y₀) = l c₀)
    (y : HomotopyGroup (Fin n) Y y₀) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (endpointMap r) h
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mappingPathConst r) rfl y) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₀ y := by
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
  exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (endpointMap_comp_const r) _ _ y

theorem hoY_eq (n : ℕ) (z : HomotopyGroup (Fin n) (hoPullback r l) (hoPoint r l c₀ y₀ h₀)) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) (rfl : hoY r l (hoPoint r l c₀ y₀ h₀) = y₀) z =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mappingPathPr r) rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoSnd r l) rfl z) := by
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]; rfl

theorem pr_injective (n : ℕ) :
    Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (mappingPathPr r)
      (rfl : mappingPathPr r (mappingPathConst r y₀) = y₀)) :=
  ((isCubicalWeakEquivalence_mappingPathPr r).2.2 n _).1

theorem pr_const (n : ℕ) (y : HomotopyGroup (Fin n) Y y₀) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mappingPathPr r) (rfl : mappingPathPr r (mappingPathConst r y₀) = y₀)
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mappingPathConst r) rfl y) = y := by
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
  exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (mappingPathPr_comp_const r) _ rfl y).trans
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply y)

/-- **Trivial kernel** of `(hoY_*, hoFst_*) : π_{m+1}(Y ×^h_B C) → π_{m+1} Y × π_{m+1} C`, when
`π_{m+2} Y × π_{m+2} C → π_{m+2} B`, `(y, c) ↦ r_* y · l_* c`, is surjective. -/
theorem ho_injective (m : ℕ)
    (hsurj : ∀ w : HomotopyGroup (Fin (m + 2)) B (l c₀),
      ∃ (y : HomotopyGroup (Fin (m + 2)) Y y₀) (c : HomotopyGroup (Fin (m + 2)) C c₀),
        w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r h₀ y * StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl c)
    (z : HomotopyGroup (Fin (m + 1)) (hoPullback r l) (hoPoint r l c₀ y₀ h₀))
    (hY : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoY r l) rfl z = 1)
    (hC : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoFst r l) rfl z = 1) : z = 1 := by
  have hF := isCubicalWeakEquivalence_fiberMap_ho r l c₀
  refine ladder_injective (hoSnd r l) l (pullback_square l (endpointMap r))
    (isSerreFibration_hoFst r l) (isSerreFibration_endpointMap r) (hoFiberPt r l h₀) m
    (hF.2.2 (m + 1) _).1 (fun w => ?_) z ?_ hC
  · obtain ⟨y, c, rfl⟩ := hsurj w
    refine ⟨StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mappingPathConst r) rfl y, c, ?_⟩
    congr 1
    exact (endpoint_const r l h₀ (m + 2) _ y).symm
  · apply pr_injective r (m + 1)
    have := hoY_eq r l h₀ (m + 1) z
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply] at hY
    refine (this.symm.trans hY).trans ?_
    exact (map_one (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) (mappingPathPr r)
      (rfl : mappingPathPr r (mappingPathConst r y₀) = y₀))).symm

/-- **The pullback property**: every pair `(y, c)` with `r_* y = l_* c` in `π_{m+1} B` comes from
`π_{m+1}(Y ×^h_B C)`. -/
theorem ho_pullback (m : ℕ) (y : HomotopyGroup (Fin (m + 1)) Y y₀)
    (c : HomotopyGroup (Fin (m + 1)) C c₀)
    (hyc : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₀ y = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl c) :
    ∃ z : HomotopyGroup (Fin (m + 1)) (hoPullback r l) (hoPoint r l c₀ y₀ h₀),
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) rfl z = y ∧
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r l) rfl z = c := by
  have hF := isCubicalWeakEquivalence_fiberMap_ho r l c₀
  obtain ⟨z, hz1, hz2⟩ := ladder_pullback (hoSnd r l) l (pullback_square l (endpointMap r))
    (isSerreFibration_hoFst r l) (isSerreFibration_endpointMap r) (hoFiberPt r l h₀) m
    (hF.2.2 m _).1 (hF.2.2 (m + 1) _).2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mappingPathConst r) rfl y) c
    ((endpoint_const r l h₀ (m + 1) _ y).trans hyc)
  refine ⟨z, (hoY_eq r l h₀ (m + 1) z).trans ?_, hz2⟩
  change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mappingPathPr r) rfl
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoSnd r l) rfl z) = y
  exact (congrArg _ hz1).trans (pr_const r (m + 1) y)

/-- **The square commutes on homotopy groups**: `r_* ∘ hoY_* = l_* ∘ hoFst_*` (the square of
spaces commutes only up to the canonical homotopy). -/
theorem ho_square (n : ℕ) (z : HomotopyGroup (Fin n) (hoPullback r l) (hoPoint r l c₀ y₀ h₀)) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₀ (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) rfl z) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r l) rfl z) := by
  obtain ⟨y, hy⟩ := ((isCubicalWeakEquivalence_mappingPathConst r).2.2 n y₀).2
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoSnd r l) (rfl : hoSnd r l (hoPoint r l c₀ y₀ h₀) =
      mappingPathConst r y₀) z)
  have h1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) rfl z = y := by
    exact (hoY_eq r l h₀ n z).trans ((congrArg _ hy.symm).trans (pr_const r n y))
  have h2 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r l) rfl z) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (endpointMap r) (hoPoint r l c₀ y₀ h₀).2.symm
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoSnd r l) rfl z) := by
    refine (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ z).trans ?_
    refine (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (pullback_square l (endpointMap r)).symm _ ?_ z).trans ?_
    · exact (hoPoint r l c₀ y₀ h₀).2.symm
    · exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ z).symm
  refine (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₀) h1).trans ?_
  refine Eq.trans ?_ h2.symm
  exact ((endpoint_const r l h₀ n _ y).symm.trans (congrArg _ hy))

/-- **Connectivity.** If `Y`, `B`, `C` are path connected with trivial `π₁` everywhere and
`π₂ Y × π₂ C → π₂ B` is surjective, then `Y ×^h_B C` is simply connected. -/
theorem ho_simplyConnected [PathConnectedSpace Y] [PathConnectedSpace B] [PathConnectedSpace C]
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y))
    (hB1 : ∀ b : B, Subsingleton (HomotopyGroup (Fin 1) B b))
    (hC1 : ∀ c : C, Subsingleton (HomotopyGroup (Fin 1) C c))
    (hsurj : ∀ w : HomotopyGroup (Fin 2) B (l c₀),
      ∃ (y : HomotopyGroup (Fin 2) Y y₀) (c : HomotopyGroup (Fin 2) C c₀),
        w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r h₀ y * StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl c) :
    SimplyConnectedSpace (hoPullback r l) := by
  set x₀ := hoPoint r l c₀ y₀ h₀
  have hfib : ∀ x x' : fiber (hoFst r l) c₀, Joined x.1 x'.1 := by
    intro x x'
    have := (mappingPathFiber_simple r hY1 hB1 (l c₀)).1
    let φ := pullbackFiberHomeomorph l (endpointMap r) c₀
    have hj : Joined (φ.symm (φ x)) (φ.symm (φ x')) :=
      (PathConnectedSpace.joined (φ x) (φ x')).map φ.symm.continuous
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at hj
    exact hj.map continuous_subtype_val
  have hpc : PathConnectedSpace (hoPullback r l) := by
    refine ⟨⟨x₀⟩, fun z z' => ?_⟩
    have hz : ∀ z, Joined z x₀ := fun z => by
      obtain ⟨x, hx⟩ := exists_fiber_joined (isSerreFibration_hoFst r l)
        (PathConnectedSpace.joined (hoFst r l z) c₀)
      exact hx.trans (hfib x (hoFiberPt r l h₀))
    exact (hz z).trans (hz z').symm
  refine SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun z => ?_
  have h0 : Subsingleton (HomotopyGroup (Fin 1) (hoPullback r l) x₀) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ a : HomotopyGroup (Fin 1) (hoPullback r l) x₀, a = 1 := fun a =>
      ho_injective r l h₀ 0 hsurj a (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [key a, key b]
  exact (Serre.basepointChange (PathConnectedSpace.somePath x₀ z) 1).symm.subsingleton

end Groups

end HoPullback

end StableAdams.ArithmeticFractureSquare.ArithmeticFracture
