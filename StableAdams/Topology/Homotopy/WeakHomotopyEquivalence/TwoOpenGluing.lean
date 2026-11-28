module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOpenGridLifting
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Cube.GridCover.Lifting
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOpenGridCover
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty

@[expose] public section

/-!
# Two-open-set gluing (`two-open-set-weak-equivalence-gluing`)

For `f : X → Y` and an open cover `Y = U ∪ V` such that the restrictions
`f⁻¹U → U`, `f⁻¹V → V`, `f⁻¹(U ∩ V) → U ∩ V` are weak homotopy equivalences:

* **`two_open_relative`**: for every `g : I^r → Y`, every union `D` of coordinate faces and every
  `a : D → X` with `f a = g|_D`, there are `h : I^r → X` with `h|_D = a` and a homotopy `f h ≃ g`
  relative to `D`;
* **`two_open_weak`**: `f` is a weak homotopy equivalence.

The proof lifts first over the grid cells of `A ∩ B` through `f⁻¹(U ∩ V) → U ∩ V`, then over `A`
and over `B` relative to the previous lift with its exact track, and glues. No further lifting
through `f` itself occurs. No separation or CW-type hypothesis is made on `X`, `Y`, `U`, `V`.
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.SimplicialSpaceRealization

/-- The restriction of `f` over a subset of the target. -/
def restrictPre {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (S : Set Y) :
    C(f ⁻¹' S, S) :=
  ⟨fun x => ⟨f x, x.2⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩

theorem contSub {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {p : β → Prop}
    {F : α → Subtype p} (h : Continuous fun x => (F x).1) : Continuous F :=
  continuous_induced_rng.2 h

/-- Postcomposition of paths with a continuous map. -/
def postPath {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (q : C(A, B)) :
    C(C(I, A), C(I, B)) :=
  ⟨fun γ => q.comp γ, ContinuousMap.continuous_postcomp q⟩

section Gluing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {U V : Set Y}
  (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
  (hwU : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre f U))
  (hwV : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre f V))
  (hwUV : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre f (U ∩ V)))
include hU hV hUV hwU hwV hwUV

set_option maxHeartbeats 1600000 in
/-- **Relative two-open-set gluing.** -/
theorem two_open_relative {r : ℕ} (faces : Set (Fin r × Bool)) (g : C(Cube r, Y))
    (a : C(Grid.faceSet faces, X)) (hga : ∀ x : Grid.faceSet faces, f (a x) = g x) :
    ∃ (h : C(Cube r, X)) (_ : ContinuousMap.HomotopyRel (f.comp h) g (Grid.faceSet faces)),
      ∀ x : Grid.faceSet faces, h x = a x := by
  classical
  obtain ⟨N, hN, A, B, hA, hB, hcov, hAU, hBV⟩ := Grid.exists_grid_cover g hU hV hUV
  set RS := Grid.realSet (r := r) hN with hRS
  let D := Grid.faceCells (N := N) faces
  have hD : Grid.DownClosed D := Grid.downClosed_faceCells hN faces
  have hDs : RS D = Grid.faceSet faces := Grid.realSet_faceCells hN faces
  have hcl : ∀ {F : Set (Grid.Cell r N)}, Grid.DownClosed F → IsClosed (RS F) :=
    fun hF => Grid.isClosed_realSet hN hF
  have hdc_inter : ∀ {F G : Set (Grid.Cell r N)}, Grid.DownClosed F → Grid.DownClosed G →
      Grid.DownClosed (F ∩ G) := fun hF hG c hc d hd => ⟨hF c hc.1 d hd, hG c hc.2 d hd⟩
  have hdc_union : ∀ {F G : Set (Grid.Cell r N)}, Grid.DownClosed F → Grid.DownClosed G →
      Grid.DownClosed (F ∪ G) := fun hF hG c hc d hd => hc.elim (fun h => Or.inl (hF c h d hd))
        (fun h => Or.inr (hG c h d hd))
  -- the given lift on the faces
  have hmemD : ∀ x ∈ RS D, x ∈ Grid.faceSet faces := fun x hx => hDs ▸ hx
  have haD : ∀ x (hx : x ∈ RS D), f (a ⟨x, hmemD x hx⟩) = g x := fun x hx => hga ⟨x, _⟩
  -- Step 1: over A ∩ B, relative to D ∩ A ∩ B, through f⁻¹(U ∩ V) → U ∩ V
  let F1 := A ∩ B
  let G1 := D ∩ (A ∩ B)
  have hG1F1 : G1 ⊆ F1 := fun c hc => hc.2
  let g1 : C(RS F1, (U ∩ V : Set Y)) := ⟨fun z => ⟨g z, hAU z z.2.1, hBV z z.2.2⟩,
    contSub (g.continuous.comp continuous_subtype_val)⟩
  let a1 : C(RS G1, f ⁻¹' (U ∩ V)) := ⟨fun x => ⟨a ⟨x, hmemD x x.2.1⟩, by
    show f _ ∈ U ∩ V; rw [haD x x.2.1]; exact ⟨hAU x x.2.2.1, hBV x x.2.2.2⟩⟩,
    contSub (a.continuous.comp (contSub continuous_subtype_val))⟩
  let HG1 : C(RS G1, C(I, (U ∩ V : Set Y))) :=
    ⟨fun x => ContinuousMap.const I (g1 ⟨x, hG1F1 x.2⟩),
      ContinuousMap.continuous_const'.comp (g1.continuous.comp
        (contSub continuous_subtype_val))⟩
  obtain ⟨h01, H01, h01_0, h01_1, h01_G, H01_G⟩ := Grid.gridLift hN (restrictPre f (U ∩ V)) hwUV
    (hdc_inter hA hB) (hdc_inter hD (hdc_inter hA hB)) hG1F1 g1 a1 HG1
    (fun x => Subtype.ext (haD x x.2.1).symm) (fun x => rfl)
  -- the value of `h01` in `X`
  have h01_val : ∀ x (hx : x ∈ RS G1), (h01 ⟨x, hx.2⟩ : X) = a ⟨x, hmemD x hx.1⟩ := fun x hx => by
    have := h01_G ⟨x, hx⟩
    exact congrArg Subtype.val this
  have H01_val : ∀ x (hx : x ∈ RS G1) t, (H01 ⟨x, hx.2⟩ t : Y) = g x := fun x hx t => by
    rw [H01_G ⟨x, hx⟩]; rfl
  -- Steps 2 and 3: over A (resp. B) relative to (D ∩ A) ∪ (A ∩ B), through f⁻¹U → U (resp. V)
  have step : ∀ (S : Set Y) (F : Set (Grid.Cell r N)) (hF : Grid.DownClosed F) (hSF : ∀ x ∈ RS F, g x ∈ S)
      (hFAB : A ∩ B ⊆ F) (hUVS : U ∩ V ⊆ S),
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre f S) →
      ∃ (hS : C(RS F, f ⁻¹' S)) (HS : C(RS F, C(I, S))), (∀ z, HS z 0 = restrictPre f S (hS z)) ∧
        (∀ z, (HS z 1 : Y) = g z) ∧
        (∀ x (hx : x ∈ RS (D ∩ F)), (hS ⟨x, hx.2⟩ : X) = a ⟨x, hmemD x hx.1⟩) ∧
        (∀ x (hx : x ∈ RS (D ∩ F)) t, (HS ⟨x, hx.2⟩ t : Y) = g x) ∧
        (∀ x (hx : x ∈ RS (A ∩ B)), (hS ⟨x, hFAB hx⟩ : X) = h01 ⟨x, hx⟩) ∧
        (∀ x (hx : x ∈ RS (A ∩ B)) t, (HS ⟨x, hFAB hx⟩ t : Y) = H01 ⟨x, hx⟩ t) := by
    intro S F hF hSF hFAB hUVS hwS
    let G2 := (D ∩ F) ∪ (A ∩ B)
    have hG2F : G2 ⊆ F := union_subset (fun c hc => hc.2) hFAB
    have hG2 : Grid.DownClosed G2 := hdc_union (hdc_inter hD hF) (hdc_inter hA hB)
    let gS : C(RS F, S) := ⟨fun z => ⟨g z, hSF z z.2⟩,
      contSub (g.continuous.comp continuous_subtype_val)⟩
    let aDF : C(RS (D ∩ F), f ⁻¹' S) := ⟨fun x => ⟨a ⟨x, hmemD x x.2.1⟩, by
      show f _ ∈ S; rw [haD x x.2.1]; exact hSF x x.2.2⟩,
      contSub (a.continuous.comp (contSub continuous_subtype_val))⟩
    let h01S : C(RS (A ∩ B), f ⁻¹' S) :=
      ⟨fun z => (⟨((h01 z : f ⁻¹' (U ∩ V)) : X), hUVS (h01 z).2⟩ : f ⁻¹' S), by fun_prop⟩
    have hagree : ∀ x (h1 : x ∈ RS (D ∩ F)) (h2 : x ∈ RS (A ∩ B)), aDF ⟨x, h1⟩ = h01S ⟨x, h2⟩ := by
      intro x h1 h2
      apply Subtype.ext
      exact (h01_val x ⟨h1.1, h2⟩).symm
    let a2 : C(RS G2, f ⁻¹' S) := Grid.glue (hcl (hdc_inter hD hF)) (hcl (hdc_inter hA hB)) aDF h01S hagree
    let incS : C((U ∩ V : Set Y), S) := ⟨fun y => ⟨y, hUVS y.2⟩, contSub continuous_subtype_val⟩
    let HDF : C(RS (D ∩ F), C(I, S)) := ⟨fun x => ContinuousMap.const I (gS ⟨x, x.2.2⟩),
      ContinuousMap.continuous_const'.comp (gS.continuous.comp
        (contSub continuous_subtype_val))⟩
    let H01S : C(RS (A ∩ B), C(I, S)) := (postPath incS).comp H01
    have hagreeH : ∀ x (h1 : x ∈ RS (D ∩ F)) (h2 : x ∈ RS (A ∩ B)), HDF ⟨x, h1⟩ = H01S ⟨x, h2⟩ := by
      intro x h1 h2
      ext t
      change g x = (H01 ⟨x, h2⟩ t : Y)
      exact (H01_val x ⟨h1.1, h2⟩ t).symm
    let HG2 : C(RS G2, C(I, S)) := Grid.glue (hcl (hdc_inter hD hF)) (hcl (hdc_inter hA hB)) HDF H01S hagreeH
    have ea_l : ∀ x (hx : x ∈ RS (D ∩ F)), a2 ⟨x, Or.inl hx⟩ = aDF ⟨x, hx⟩ :=
      fun x hx => Grid.glue_left _ _ _ _ _ x hx
    have ea_r : ∀ x (hx : x ∈ RS (A ∩ B)), a2 ⟨x, Or.inr hx⟩ = h01S ⟨x, hx⟩ :=
      fun x hx => Grid.glue_right _ _ _ _ _ x hx
    have eH_l : ∀ x (hx : x ∈ RS (D ∩ F)), HG2 ⟨x, Or.inl hx⟩ = HDF ⟨x, hx⟩ :=
      fun x hx => Grid.glue_left _ _ _ _ _ x hx
    have eH_r : ∀ x (hx : x ∈ RS (A ∩ B)), HG2 ⟨x, Or.inr hx⟩ = H01S ⟨x, hx⟩ :=
      fun x hx => Grid.glue_right _ _ _ _ _ x hx
    obtain ⟨hS, HS, hS0, hS1, hSG, HSG⟩ := Grid.gridLift hN (restrictPre f S) hwS hF hG2 hG2F gS a2 HG2
      (fun x => by
        rcases x with ⟨x, hx1 | hx2⟩
        · change HG2 ⟨x, Or.inl hx1⟩ 0 = restrictPre f S (a2 ⟨x, Or.inl hx1⟩)
          rw [eH_l x hx1, ea_l x hx1]
          apply Subtype.ext
          exact (haD x hx1.1).symm
        · change HG2 ⟨x, Or.inr hx2⟩ 0 = restrictPre f S (a2 ⟨x, Or.inr hx2⟩)
          rw [eH_r x hx2, ea_r x hx2]
          apply Subtype.ext
          change (H01 ⟨x, hx2⟩ 0 : Y) = f (h01 ⟨x, hx2⟩)
          rw [h01_0]; rfl)
      (fun x => by
        rcases x with ⟨x, hx1 | hx2⟩
        · change HG2 ⟨x, Or.inl hx1⟩ 1 = _
          rw [eH_l x hx1]; rfl
        · change HG2 ⟨x, Or.inr hx2⟩ 1 = _
          rw [eH_r x hx2]
          apply Subtype.ext
          change (H01 ⟨x, hx2⟩ 1 : Y) = g x
          rw [h01_1]; rfl)
    refine ⟨hS, HS, hS0, fun z => congrArg Subtype.val (hS1 z), fun x hx => ?_, fun x hx t => ?_,
      fun x hx => ?_, fun x hx t => ?_⟩
    · have := hSG ⟨x, Or.inl hx⟩
      rw [show (⟨x, hG2F (Or.inl hx)⟩ : RS F) = ⟨x, hx.2⟩ from rfl] at this
      rw [this]
      change (a2 ⟨x, Or.inl hx⟩ : X) = _
      rw [ea_l x hx]; rfl
    · have := HSG ⟨x, Or.inl hx⟩
      rw [show (⟨x, hG2F (Or.inl hx)⟩ : RS F) = ⟨x, hx.2⟩ from rfl] at this
      rw [this]
      change ((HG2 ⟨x, Or.inl hx⟩) t : Y) = _
      rw [eH_l x hx]; rfl
    · have := hSG ⟨x, Or.inr hx⟩
      rw [show (⟨x, hG2F (Or.inr hx)⟩ : RS F) = ⟨x, hFAB hx⟩ from rfl] at this
      rw [this]
      change (a2 ⟨x, Or.inr hx⟩ : X) = _
      rw [ea_r x hx]; rfl
    · have := HSG ⟨x, Or.inr hx⟩
      rw [show (⟨x, hG2F (Or.inr hx)⟩ : RS F) = ⟨x, hFAB hx⟩ from rfl] at this
      rw [this]
      change ((HG2 ⟨x, Or.inr hx⟩) t : Y) = _
      rw [eH_r x hx]; rfl
  obtain ⟨hU', HU', hU0, hU1, hUD, HUD, hUAB, HUAB⟩ := step U A hA hAU (fun c hc => hc.1)
    inter_subset_left hwU
  obtain ⟨hV', HV', hV0, hV1, hVD, HVD, hVAB, HVAB⟩ := step V B hB hBV (fun c hc => hc.2)
    inter_subset_right hwV
  -- Step 4: glue over A ∪ B = I^r
  let hAX : C(RS A, X) := (⟨Subtype.val, continuous_subtype_val⟩ : C(f ⁻¹' U, X)).comp hU'
  let hBX : C(RS B, X) := (⟨Subtype.val, continuous_subtype_val⟩ : C(f ⁻¹' V, X)).comp hV'
  have hagr : ∀ x (h1 : x ∈ RS A) (h2 : x ∈ RS B), hAX ⟨x, h1⟩ = hBX ⟨x, h2⟩ := fun x h1 h2 =>
    (hUAB x ⟨h1, h2⟩).trans (hVAB x ⟨h1, h2⟩).symm
  let HAY : C(RS A, C(I, Y)) := (postPath ⟨Subtype.val, continuous_subtype_val⟩).comp HU'
  let HBY : C(RS B, C(I, Y)) := (postPath ⟨Subtype.val, continuous_subtype_val⟩).comp HV'
  have hagrH : ∀ x (h1 : x ∈ RS A) (h2 : x ∈ RS B), HAY ⟨x, h1⟩ = HBY ⟨x, h2⟩ := fun x h1 h2 => by
    ext t
    exact (HUAB x ⟨h1, h2⟩ t).trans (HVAB x ⟨h1, h2⟩ t).symm
  let hAB : C(↥(RS A ∪ RS B), X) := Grid.glue (hcl hA) (hcl hB) hAX hBX hagr
  let HAB : C(↥(RS A ∪ RS B), C(I, Y)) := Grid.glue (hcl hA) (hcl hB) HAY HBY hagrH
  let ι : C(Cube r, ↥(RS A ∪ RS B)) := ⟨fun x => ⟨x, hcov ▸ mem_univ x⟩,
    contSub continuous_id⟩
  have eh_l : ∀ x (h1 : x ∈ RS A), hAB ⟨x, Or.inl h1⟩ = hAX ⟨x, h1⟩ :=
    fun x h1 => Grid.glue_left _ _ _ _ _ x h1
  have eh_r : ∀ x (h2 : x ∈ RS B), hAB ⟨x, Or.inr h2⟩ = hBX ⟨x, h2⟩ :=
    fun x h2 => Grid.glue_right _ _ _ _ _ x h2
  have eHH_l : ∀ x (h1 : x ∈ RS A), HAB ⟨x, Or.inl h1⟩ = HAY ⟨x, h1⟩ :=
    fun x h1 => Grid.glue_left _ _ _ _ _ x h1
  have eHH_r : ∀ x (h2 : x ∈ RS B), HAB ⟨x, Or.inr h2⟩ = HBY ⟨x, h2⟩ :=
    fun x h2 => Grid.glue_right _ _ _ _ _ x h2
  have hcases : ∀ x : Cube r, (∃ h1 : x ∈ RS A, ι x = ⟨x, Or.inl h1⟩) ∨
      ∃ h2 : x ∈ RS B, ι x = ⟨x, Or.inr h2⟩ := fun x => by
    rcases (ι x).2 with h1 | h2
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h2, rfl⟩
  refine ⟨hAB.comp ι,
    { toFun := fun q => HAB (ι q.2) q.1
      continuous_toFun := by fun_prop
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_
      prop' := fun t x hx => ?_ }, fun x => ?_⟩
  · rcases hcases x with ⟨h1, he⟩ | ⟨h2, he⟩
    · change HAB (ι x) 0 = f (hAB (ι x))
      rw [he, eHH_l x h1, eh_l x h1]
      exact congrArg Subtype.val (hU0 _)
    · change HAB (ι x) 0 = f (hAB (ι x))
      rw [he, eHH_r x h2, eh_r x h2]
      exact congrArg Subtype.val (hV0 _)
  · rcases hcases x with ⟨h1, he⟩ | ⟨h2, he⟩
    · change HAB (ι x) 1 = g x
      rw [he, eHH_l x h1]
      exact hU1 _
    · change HAB (ι x) 1 = g x
      rw [he, eHH_r x h2]
      exact hV1 _
  · have hxD : x ∈ RS D := by rw [hDs]; exact hx
    change HAB (ι x) t = f (hAB (ι x))
    rcases hcases x with ⟨h1, he⟩ | ⟨h2, he⟩
    · rw [he, eHH_l x h1, eh_l x h1]
      change (HU' ⟨x, h1⟩ t : Y) = f (hU' ⟨x, h1⟩)
      rw [HUD x ⟨hxD, h1⟩ t, hUD x ⟨hxD, h1⟩, haD x hxD]
    · rw [he, eHH_r x h2, eh_r x h2]
      change (HV' ⟨x, h2⟩ t : Y) = f (hV' ⟨x, h2⟩)
      rw [HVD x ⟨hxD, h2⟩ t, hVD x ⟨hxD, h2⟩, haD x hxD]
  · have hxD : x.1 ∈ RS D := by rw [hDs]; exact x.2
    change hAB (ι x) = a x
    rcases hcases x with ⟨h1, he⟩ | ⟨h2, he⟩
    · rw [he, eh_l x h1]
      exact hUD x ⟨hxD, h1⟩
    · rw [he, eh_r x h2]
      exact hVD x ⟨hxD, h2⟩

/-- **Two-open-set gluing of weak equivalences.** -/
theorem two_open_weak : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f := by
  refine isWeak_of_clp fun k g a hga => ?_
  have hset : Grid.faceSet (r := k) univ = cubeBoundary k := Grid.faceSet_univ
  let a' : C(Grid.faceSet (r := k) univ, X) :=
    a.comp ⟨fun x => ⟨x, (show x.1 ∈ cubeBoundary k from hset ▸ x.2)⟩,
      contSub continuous_subtype_val⟩
  obtain ⟨h, H, hh⟩ := two_open_relative f hU hV hUV hwU hwV hwUV univ g a' fun x => hga _
  refine ⟨h, ⟨H.toHomotopy, fun t x hx => H.prop' t x (by rw [hset]; exact hx)⟩, fun s => ?_⟩
  exact hh ⟨s, by rw [hset]; exact s.2⟩

end Gluing

end StableAdams.SimplicialSpaceRealization
