module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Category.CGWH.WeakHausdorff.CompactImage
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.Basic
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.Cofibration.Pushout
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Latching objects of simplicial CGWH spaces

For a simplicial space `Z` and `n : ℕ`, with the ordinary latching colimit `L_n Z = latchObj Z n`
(colimit in `TopCat` over the proper surjections `[n] ↠ [k]`) and `ℓ_n = latchMap Z n`:

* `latchMap_injective` (any `Z`): by the Eilenberg–Zilber normal form of the underlying simplicial
  set, every latching representative `(α, y)` is identified with `(γ ∘ α, w)` for the nondegenerate
  `w` with `y = Z(γ) w`, and the normal form of `Z(α) y` determines it;
* `range_latchMap`: its image is the union `degenUnion Z n` of the images of all proper
  degeneracies, which is `⋃_{i < n} sᵢ(Z_{n-1})` (`degenUnion_succ`), and empty for `n = 0`
  (`isEmpty_latchIdx_zero`, `degenUnion_zero`);
* for simplicial CGWH `Z` (`IsCGWHSimplicial`): `isClosed_degenUnion`,
  **`isClosedEmbedding_latchMap`** and `latchHomeo : L_n Z ≃ₜ degenUnion Z n` (the actual closed subspace);
* `uCompactlyGeneratedSpace_of_isClosed_subtype`: a closed subspace of a compactly generated space
  is compactly generated.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-! ### Topological preliminaries -/

/-- Weak Hausdorffness (images of compact Hausdorff spaces are closed). -/
abbrev WH (X : Type u) [TopologicalSpace X] : Prop := StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff X

theorem isClosed_fixed {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]
    (hX : WH X) (e : C(X, X)) : IsClosed {x | e x = x} :=
  UCompactlyGeneratedSpace.isClosed fun K g =>
    StableAdams.ArithmeticFractureSquare.NDR.isClosed_eq_of_isWeakHausdorff hX (e.comp g) g

/-- A map with a continuous left inverse into a CGWH space is a closed embedding. -/
theorem isClosedEmbedding_of_leftInverse {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] (hY : WH Y) (s : C(X, Y)) (d : C(Y, X))
    (h : ∀ x, d (s x) = x) : IsClosedEmbedding s := by
  have hrange : Set.range s = {y | (s.comp d) y = y} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; simp [h]
    · intro hy; exact ⟨d y, hy⟩
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap s.continuous
    (Function.LeftInverse.injective h) fun C hC => ?_
  have : s '' C = Set.range s ∩ d ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, by simpa [h] using hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, by simpa [h] using hx, rfl⟩
  rw [this, hrange]
  exact (isClosed_fixed hY _).inter (hC.preimage d.continuous)

/-- A simplicial CGWH space: every level is compactly generated and weak Hausdorff. -/
structure IsCGWHSimplicial (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : Prop where
  cg : ∀ n, UCompactlyGeneratedSpace.{u} (Z.obj n)
  wh : ∀ n, WH (Z.obj n)

section Latch

variable (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) (n : ℕ)

/-- The underlying simplicial set. -/
abbrev uZ : SSet.{u} := Z ⋙ forget TopCat

instance finite_latchIdx : Finite (LatchIdx n) := by
  refine Finite.of_injective (β := Σ k : Fin n, (Fin (n + 1) → Fin (k + 1)))
    (fun α => ⟨⟨α.k, α.lt⟩, fun i => α.hom.toOrderHom i⟩) ?_
  rintro ⟨k, hk, f, hf⟩ ⟨k', hk', f', hf'⟩ h
  simp only [Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have : f = f' := by
    ext i : 3
    exact congrFun (eq_of_heq h2) i
  subst this
  rfl

theorem isEmpty_latchIdx_zero : IsEmpty (LatchIdx 0) := ⟨fun α => absurd α.lt (Nat.not_lt_zero _)⟩

/-- The latching inclusion of the summand at `α`. -/
abbrev latchι (α : LatchIdx n) : Z.obj (op (SimplexCategory.mk α.k)) ⟶ latchObj Z n :=
  colimit.ι (latchDiag Z n) α

theorem latchMap_ι (α : LatchIdx n) (y : Z.obj (op (SimplexCategory.mk α.k))) :
    latchMap Z n (latchι Z n α y) = Z.map α.hom.op y := by
  exact ConcreteCategory.congr_hom (colimit.ι_desc (latchCocone Z n) α) y

theorem exists_latchι (x : latchObj Z n) : ∃ α y, latchι Z n α y = x := by
  obtain ⟨α, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat.{u}) (colimit.isColimit (latchDiag Z n))) x
  exact ⟨α, y, hy⟩

/-- The index `γ ∘ α`. -/
def latchComp (α : LatchIdx n) {m : ℕ} (γ : SimplexCategory.mk α.k ⟶ SimplexCategory.mk m)
    [Epi γ] : LatchIdx n where
  k := m
  lt := lt_of_le_of_lt (by
    have := SimplexCategory.len_le_of_epi γ
    simpa using this) α.lt
  hom := α.hom ≫ γ
  epi := by haveI := α.epi; infer_instance

theorem latchι_map (α : LatchIdx n) {m : ℕ} (γ : SimplexCategory.mk α.k ⟶ SimplexCategory.mk m)
    [Epi γ] (w : Z.obj (op (SimplexCategory.mk m))) :
    latchι Z n α (Z.map γ.op w) = latchι Z n (latchComp n α γ) w := by
  let f : LatchHom (latchComp n α γ) α := ⟨γ, ‹Epi γ›, rfl⟩
  have := colimit.w (latchDiag Z n) (f : latchComp n α γ ⟶ α)
  change (Z.map γ.op ≫ latchι Z n α) w = _
  exact ConcreteCategory.congr_hom this w

/-- **The latching map is injective** (any simplicial space). -/
theorem latchMap_injective : Function.Injective (latchMap Z n) := by
  intro x x' h
  obtain ⟨α, y, rfl⟩ := exists_latchι Z n x
  obtain ⟨β, y', rfl⟩ := exists_latchι Z n x'
  obtain ⟨m, γ, hγ, w, hw⟩ := (uZ Z).exists_nonDegenerate y
  obtain ⟨m', γ', hγ', w', hw'⟩ := (uZ Z).exists_nonDegenerate y'
  change y = Z.map γ.op w.1 at hw
  change y' = Z.map γ'.op w'.1 at hw'
  subst hw hw'
  rw [latchMap_ι, latchMap_ι] at h
  have h' : Z.map (α.hom ≫ γ).op w.1 = Z.map (β.hom ≫ γ').op w'.1 := by
    rw [op_comp, Z.map_comp, op_comp, Z.map_comp]
    exact h
  haveI := α.epi
  haveI := β.epi
  have hm : m = m' := (uZ Z).unique_nonDegenerate_dim (Z.map (α.hom ≫ γ).op w.1)
    (α.hom ≫ γ) w rfl (β.hom ≫ γ') w' h'
  subst hm
  have hww : w = w' := (uZ Z).unique_nonDegenerate_simplex (Z.map (α.hom ≫ γ).op w.1)
    (α.hom ≫ γ) w rfl (β.hom ≫ γ') w' h'
  have hff : α.hom ≫ γ = β.hom ≫ γ' := (uZ Z).unique_nonDegenerate_map
    (Z.map (α.hom ≫ γ).op w.1) (α.hom ≫ γ) w rfl (β.hom ≫ γ') w' h'
  subst hww
  rw [latchι_map, latchι_map]
  have key : ∀ (f f' : SimplexCategory.mk n ⟶ SimplexCategory.mk m) (hl hl' : m < n)
      (hf : Epi f) (hf' : Epi f'), f = f' →
      latchι Z n ⟨m, hl, f, hf⟩ w.1 = latchι Z n ⟨m, hl', f', hf'⟩ w.1 := by
    rintro f f' - - - - rfl; rfl
  exact key _ _ _ _ _ _ hff

/-- The union of the images of all proper degeneracies in `Z_n`. -/
def degenUnion : Set (Z.obj (op (SimplexCategory.mk n))) :=
  ⋃ α : LatchIdx n, Set.range (Z.map α.hom.op)

theorem range_latchMap : Set.range (latchMap Z n) = degenUnion Z n := by
  ext x
  simp only [degenUnion, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨α, y, rfl⟩ := exists_latchι Z n y
    exact ⟨α, y, (latchMap_ι Z n α y).symm⟩
  · rintro ⟨α, y, rfl⟩
    exact ⟨latchι Z n α y, latchMap_ι Z n α y⟩

theorem degenUnion_zero : degenUnion Z 0 = ∅ := by
  haveI := isEmpty_latchIdx_zero
  simp [degenUnion]

/-- The latching union is the union of the elementary degeneracies `sᵢ(Z_{n-1})`. -/
theorem degenUnion_succ (n : ℕ) :
    degenUnion Z (n + 1) = ⋃ i : Fin (n + 1), Set.range (Z.map (SimplexCategory.σ i).op) := by
  ext x
  simp only [degenUnion, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨α, y, rfl⟩
    have hx : Z.map α.hom.op y ∈ (uZ Z).degenerate (n + 1) := by
      haveI := α.epi
      exact ⟨α.k, α.lt, α.hom, y, rfl⟩
    rw [SSet.degenerate_eq_iUnion_range_σ] at hx
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 hx
    exact ⟨i, z, hz⟩
  · rintro ⟨i, y, rfl⟩
    exact ⟨⟨n, Nat.lt_succ_self n, SimplexCategory.σ i, inferInstance⟩, y, rfl⟩

variable {Z}

/-- Every proper degeneracy `Z(α)` is a closed embedding into a CGWH level. -/
theorem isClosedEmbedding_degen (hZ : IsCGWHSimplicial Z) (α : LatchIdx n) :
    IsClosedEmbedding (Z.map α.hom.op) := by
  haveI := α.epi
  haveI := hZ.cg (op (SimplexCategory.mk n))
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi α.hom
  refine isClosedEmbedding_of_leftInverse (hZ.wh _) (Z.map α.hom.op).hom (Z.map s.op).hom
    fun y => ?_
  change (Z.map α.hom.op ≫ Z.map s.op) y = y
  rw [← Z.map_comp, ← op_comp, hs, op_id, Z.map_id]
  rfl

theorem isClosed_degenUnion (hZ : IsCGWHSimplicial Z) : IsClosed (degenUnion Z n) :=
  isClosed_iUnion_of_finite fun α => (isClosedEmbedding_degen n hZ α).isClosed_range

/-- **The latching map of a simplicial CGWH space is a closed embedding.** -/
theorem isClosedEmbedding_latchMap (hZ : IsCGWHSimplicial Z) :
    IsClosedEmbedding (latchMap Z n) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (latchMap Z n).hom.continuous
    (latchMap_injective Z n) fun F hF => ?_
  rw [TopCat.isClosed_iff_of_isColimit _ (colimit.isColimit (latchDiag Z n))] at hF
  have : latchMap Z n '' F = ⋃ α : LatchIdx n, Z.map α.hom.op '' (latchι Z n α ⁻¹' F) := by
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨α, z, rfl⟩ := exists_latchι Z n y
      exact ⟨α, z, hy, (latchMap_ι Z n α z).symm⟩
    · rintro ⟨α, z, hz, rfl⟩
      exact ⟨_, hz, latchMap_ι Z n α z⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun α => (isClosedEmbedding_degen n hZ α).isClosedMap _ (hF α)

/-- **`L_n Z` is the actual closed subspace `⋃ sᵢ(Z_{n-1})` of `Z_n`.** -/
def latchHomeo (hZ : IsCGWHSimplicial Z) : latchObj Z n ≃ₜ degenUnion Z n :=
  ((isClosedEmbedding_latchMap n hZ).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (range_latchMap Z n))

theorem latchHomeo_apply (hZ : IsCGWHSimplicial Z) (x : latchObj Z n) :
    (latchHomeo n hZ x : Z.obj (op (SimplexCategory.mk n))) = latchMap Z n x := rfl

end Latch

/-! ### Closed subspaces of compactly generated spaces -/

section HEPCompare

open StableAdams.ArithmeticFractureSquare.NDR

/-- A closed subspace of a compactly generated space is compactly generated. -/
theorem uCompactlyGeneratedSpace_of_isClosed_subtype {X : Type u} [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] {C : Set X} (hC : IsClosed C) :
    UCompactlyGeneratedSpace.{u} C := by
  refine uCompactlyGeneratedSpace_of_isClosed fun s hs => ?_
  have hs' : IsClosed ((↑) '' s : Set X) := by
    refine UCompactlyGeneratedSpace.isClosed fun K g => ?_
    let K' : Set K := g ⁻¹' C
    have hK' : IsClosed K' := hC.preimage g.continuous
    haveI : CompactSpace K' := isCompact_iff_compactSpace.1 hK'.isCompact
    let g' : C(K', C) := ⟨fun k => ⟨g k.1, k.2⟩, by fun_prop⟩
    have h1 : IsClosed (g' ⁻¹' s) := hs (CompHaus.of K') g'
    have : g ⁻¹' ((↑) '' s) = (↑) '' (g' ⁻¹' s : Set K') := by
      ext k
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨c, hc, hck⟩
        have hk : k ∈ K' := by
          show g k ∈ C
          rw [← hck]; exact c.2
        refine ⟨⟨k, hk⟩, ?_, rfl⟩
        have : g' ⟨k, hk⟩ = c := Subtype.ext hck.symm
        show g' ⟨k, hk⟩ ∈ s
        rw [this]; exact hc
      · rintro ⟨k', hk', rfl⟩
        exact ⟨g' k', hk', rfl⟩
    rw [this]
    exact hK'.isClosedEmbedding_subtypeVal.isClosedMap _ h1
  have := hs'.preimage (continuous_subtype_val (p := (· ∈ C)))
  rwa [Set.preimage_image_eq _ Subtype.val_injective] at this

end HEPCompare

end StableAdams.SimplicialSpaceRealization
