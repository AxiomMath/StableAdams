module

public import StableAdams.Topology.Homotopy.Cube.GridCover.Cells
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Lifting over grid pairs (`finite-cubical-grid-cover-subcomplexes`, part 3)

For face-closed cell sets `G ⊆ F` of the `N`-grid on `I^r`:

* `glue`: finite closed pasting of maps on two closed sets;
* `extend_cell`: adding one cell whose boundary already lies in the subspace, using the right
  lifting property against `∂I^k ⊆ I^k` transported to the box by `psi`;
* **`gridRLP`**: a map with the right lifting property against every `∂I^k ⊆ I^k` has it against
  `|G| ⊆ |F|` (induction over the cells of `F \ G` by dimension);
* **`gridLift`**: for a weak homotopy equivalence `φ : X → Y`, a map `g : |F| → Y`, a lift
  `a : |G| → X` and a homotopy `φ a ≃ g|_G` extend to `h : |F| → X` and `φ h ≃ g`, restricting on
  `|G|` to the given ones *exactly* (exact-track relative lifting).
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.SimplicialSpaceRealization.Grid

/-- **Closed pasting** of maps on two closed sets. -/
def glue {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] {S T : Set X} (hS : IsClosed S)
    (hT : IsClosed T) (g : C(S, W)) (g' : C(T, W))
    (h : ∀ x (hs : x ∈ S) (ht : x ∈ T), g ⟨x, hs⟩ = g' ⟨x, ht⟩) : C(↥(S ∪ T), W) := by
  classical
  refine ⟨fun z => if hz : z.1 ∈ S then g ⟨z.1, hz⟩ else g' ⟨z.1, z.2.resolve_left hz⟩, ?_⟩
  have h1 : ContinuousOn (fun z : ↥(S ∪ T) => if hz : z.1 ∈ S then g ⟨z.1, hz⟩
      else g' ⟨z.1, z.2.resolve_left hz⟩) {z | z.1 ∈ S} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (g.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2)).congr fun z => ?_
    simp only [domRestrict_apply, Function.comp_apply]
    rw [dite_eq_left (show ((z : ↥(S ∪ T)) : X) ∈ S from z.2)]
  have h2 : ContinuousOn (fun z : ↥(S ∪ T) => if hz : z.1 ∈ S then g ⟨z.1, hz⟩
      else g' ⟨z.1, z.2.resolve_left hz⟩) {z | z.1 ∈ T} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (g'.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2)).congr fun z => ?_
    simp only [domRestrict_apply, Function.comp_apply]
    split_ifs with hz
    · exact (h _ hz z.2).symm
    · rfl
  have hu : {z : ↥(S ∪ T) | z.1 ∈ S} ∪ {z | z.1 ∈ T} = univ :=
    eq_univ_of_forall fun z => z.2
  rw [← continuousOn_univ, ← hu]
  exact h1.union_of_isClosed h2 (hS.preimage continuous_subtype_val)
    (hT.preimage continuous_subtype_val)

theorem glue_left {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] {S T : Set X}
    (hS : IsClosed S) (hT : IsClosed T) (g : C(S, W)) (g' : C(T, W)) (h) (x : X) (hx : x ∈ S) :
    glue hS hT g g' h ⟨x, Or.inl hx⟩ = g ⟨x, hx⟩ := by
  simp [glue, hx]

theorem glue_right {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] {S T : Set X}
    (hS : IsClosed S) (hT : IsClosed T) (g : C(S, W)) (g' : C(T, W)) (h) (x : X) (hx : x ∈ T) :
    glue hS hT g g' h ⟨x, Or.inr hx⟩ = g' ⟨x, hx⟩ := by
  classical
  unfold glue
  simp only [ContinuousMap.coe_mk]
  split_ifs with hs
  · exact h x hs hx
  · rfl

variable {N : ℕ} (hN : 0 < N) {r : ℕ}
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- The cube-boundary lifting property, transported to cubes on any finite index. -/
theorem hasRLPSet_boundary_of {κ : Type} [Fintype κ]
    (hp : ∀ k, HasRLPSet (cubeBoundary k) p) : HasRLPSet (_root_.Cube.boundary κ) p := by
  let eqv := Fintype.equivFin κ
  let e : (κ → I) ≃ₜ Cube (Fintype.card κ) :=
    { toFun := fun y i => y (eqv.symm i)
      invFun := fun z j => z (eqv j)
      left_inv := fun y => funext fun j => by simp
      right_inv := fun z => funext fun i => by simp
      continuous_toFun := continuous_pi fun i => continuous_apply _
      continuous_invFun := continuous_pi fun j => continuous_apply _ }
  refine (hp (Fintype.card κ)).of_homeomorph e fun y => ?_
  rw [cubeBoundary_eq_boundary]
  simp only [_root_.Cube.boundary, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨eqv.symm i, hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨eqv j, ?_⟩
    change y (eqv.symm (eqv j)) = 0 ∨ y (eqv.symm (eqv j)) = 1
    simpa using hj

/-- The box of a cell as a homeomorphic image of the cube on its interval coordinates. -/
def boxHomeo (c : Cell r N) : (J c → I) ≃ₜ box c :=
  ((continuous_psi hN c).isClosedEmbedding (psi_injective hN c)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (Set.eq_of_subset_of_subset (fun _ ⟨y, hy⟩ => hy ▸ psi_mem_box hN c y)
      fun _ hx => psi_surj hN c hx))

theorem boxHomeo_apply (c : Cell r N) (y : J c → I) : (boxHomeo hN c y : Cube r) = psi hN c y := rfl

/-- **Adding one cell.** -/
theorem extend_cell (hp : ∀ k, HasRLPSet (cubeBoundary k) p) {T : Set (Cube r)} (hT : IsClosed T)
    (c : Cell r N) (hbd : ∀ x ∈ box c, carrier hN x ≠ c → x ∈ T)
    (hint : ∀ x ∈ T, carrier hN x ≠ c) (g : C(T, E)) (h : C(↥(T ∪ box c), B))
    (hgh : ∀ x : T, h ⟨x, Or.inl x.2⟩ = p (g x)) :
    ∃ g' : C(↥(T ∪ box c), E), (∀ x : T, g' ⟨x, Or.inl x.2⟩ = g x) ∧ ∀ z, p (g' z) = h z := by
  have hJ := hasRLPSet_boundary_of (κ := J c) hp
  have hmemT : ∀ y : _root_.Cube.boundary (J c), psi hN c y.1 ∈ T := fun y =>
    hbd _ (psi_mem_box hN c y.1) ((psi_mem_boundary_iff hN c y.1).2 y.2)
  let Gb : C(_root_.Cube.boundary (J c), E) :=
    ⟨fun y => g ⟨psi hN c y.1, hmemT y⟩,
      g.continuous.comp (Continuous.subtype_mk ((continuous_psi hN c).comp continuous_subtype_val) _)⟩
  let Hb : C(J c → I, B) :=
    ⟨fun y => h ⟨psi hN c y, Or.inr (psi_mem_box hN c y)⟩,
      h.continuous.comp (Continuous.subtype_mk (continuous_psi hN c) _)⟩
  obtain ⟨l, hl, hpl⟩ := hJ Gb Hb fun y => by
    change h ⟨psi hN c y.1, _⟩ = p (g ⟨psi hN c y.1, hmemT y⟩)
    exact hgh ⟨_, hmemT y⟩
  let lb : C(box c, E) := l.comp ⟨(boxHomeo hN c).symm, (boxHomeo hN c).symm.continuous⟩
  have hagree : ∀ x (hs : x ∈ T) (hb : x ∈ box c), g ⟨x, hs⟩ = lb ⟨x, hb⟩ := by
    intro x hs hb
    set y := (boxHomeo hN c).symm ⟨x, hb⟩
    have hy : psi hN c y = x := by
      have := congrArg Subtype.val ((boxHomeo hN c).apply_symm_apply ⟨x, hb⟩)
      exact this
    have hyb : y ∈ _root_.Cube.boundary (J c) := by
      rw [← psi_mem_boundary_iff hN c y, hy]; exact hint x hs
    change g ⟨x, hs⟩ = l y
    rw [hl ⟨y, hyb⟩]
    change g ⟨x, hs⟩ = g ⟨psi hN c y, _⟩
    congr 1
    exact Subtype.ext hy.symm
  refine ⟨glue hT (isClosed_box hN c) g lb hagree, fun x => glue_left _ _ _ _ _ _ x.2, fun z => ?_⟩
  obtain ⟨x, hx⟩ := z
  by_cases hxT : x ∈ T
  · have : (⟨x, hx⟩ : ↥(T ∪ box c)) = ⟨x, Or.inl hxT⟩ := rfl
    rw [this, glue_left _ _ _ _ _ _ hxT]
    exact (hgh ⟨x, hxT⟩).symm
  · have hxb : x ∈ box c := hx.resolve_left hxT
    have : (⟨x, hx⟩ : ↥(T ∪ box c)) = ⟨x, Or.inr hxb⟩ := rfl
    rw [this, glue_right _ _ _ _ _ _ hxb]
    set y := (boxHomeo hN c).symm ⟨x, hxb⟩
    have hy : psi hN c y = x := congrArg Subtype.val ((boxHomeo hN c).apply_symm_apply ⟨x, hxb⟩)
    change p (l y) = h ⟨x, Or.inr hxb⟩
    rw [show p (l y) = Hb y from DFunLike.congr_fun hpl y]
    change h ⟨psi hN c y, _⟩ = _
    congr 1
    exact Subtype.ext hy

/-- **Right lifting against grid pairs.** -/
theorem gridRLP (hp : ∀ k, HasRLPSet (cubeBoundary k) p) {F : Set (Cell r N)}
    (hF : DownClosed F) :
    ∀ (n : ℕ) (G : Set (Cell r N)), (F \ G).ncard = n → DownClosed G → (hGF : G ⊆ F) →
      ∀ (g : C(realSet hN G, E)) (h : C(realSet hN F, B)),
        (∀ x : realSet hN G, h ⟨x, hGF x.2⟩ = p (g x)) →
        ∃ l : C(realSet hN F, E), (∀ x : realSet hN G, l ⟨x, hGF x.2⟩ = g x) ∧ ∀ z, p (l z) = h z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hG hGF g h hgh
  by_cases hemp : (F \ G) = ∅
  · have hFG : F = G := Subset.antisymm (fun c hc => by
      by_contra hcG; exact (eq_empty_iff_forall_notMem.1 hemp) c ⟨hc, hcG⟩) hGF
    subst hFG
    exact ⟨g, fun x => rfl, fun z => (hgh z).symm⟩
  · obtain ⟨c, hc, hmin⟩ := Set.exists_min_image (F \ G) (dim (N := N))
      (Set.toFinite _) (nonempty_iff_ne_empty.2 hemp)
    have hface : ∀ d, Le d c → d ≠ c → d ∈ G := by
      intro d hdc hne
      by_contra hdG
      have := hmin d ⟨hF c hc.1 d hdc, hdG⟩
      exact absurd (dim_lt_of_lt hN hdc hne) (not_lt.2 this)
    let G' := insert c G
    have hG' : DownClosed G' := by
      rintro e (rfl | he) d hde
      · by_cases hdc : d = e
        · exact Or.inl hdc
        · exact Or.inr (hface d hde hdc)
      · exact Or.inr (hG e he d hde)
    have hG'F : G' ⊆ F := insert_subset hc.1 hGF
    have hset : realSet hN G' = realSet hN G ∪ box c := by
      ext x
      simp only [realSet, mem_insert_iff, mem_union, mem_ofPred_eq, G']
      constructor
      · rintro (h1 | h1)
        · exact Or.inr (h1 ▸ mem_box_carrier hN x)
        · exact Or.inl h1
      · rintro (h1 | h1)
        · exact Or.inr h1
        · by_cases hcx : carrier hN x = c
          · exact Or.inl hcx
          · exact Or.inr (hface _ ((mem_box_iff hN x c).1 h1) hcx)
    have hboxF : box c ⊆ realSet hN F := fun x hx => hF c hc.1 _ ((mem_box_iff hN x c).1 hx)
    have hsub : realSet hN G ∪ box c ⊆ realSet hN F := union_subset (fun x hx => hGF hx) hboxF
    let hres : C(↥(realSet hN G ∪ box c), B) :=
      h.comp ⟨fun z => ⟨z.1, hsub z.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
    obtain ⟨g', hg'1, hg'2⟩ := extend_cell hN hp (isClosed_realSet hN hG) c
      (fun x hx hne => hface _ ((mem_box_iff hN x c).1 hx) hne)
      (fun x hx hne => hc.2 (hne ▸ hx)) g hres fun x => hgh x
    let g'' : C(realSet hN G', E) :=
      g'.comp ⟨fun z => ⟨z.1, hset ▸ z.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
    have hcard : (F \ G').ncard < n := by
      rw [← hn]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      refine ⟨fun d hd => ⟨hd.1, fun h' => hd.2 (Or.inr h')⟩, fun hsub => ?_⟩
      exact (hsub hc).2 (Or.inl rfl)
    obtain ⟨l, hl1, hl2⟩ := ih _ hcard G' rfl hG' hG'F g'' h fun x => by
      change h ⟨x.1, _⟩ = p (g' ⟨x.1, _⟩)
      rw [hg'2]
      rfl
    refine ⟨l, fun x => ?_, hl2⟩
    have := hl1 ⟨x.1, Or.inr x.2⟩
    rw [show (⟨x.1, hG'F (Or.inr x.2)⟩ : realSet hN F) = ⟨x.1, hGF x.2⟩ from rfl] at this
    rw [this]
    exact hg'1 x

end StableAdams.SimplicialSpaceRealization.Grid
