module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.CoordinateBijective
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The CGWH product comparison `|K × M| ≅ k(|K| × |M|)`

* `|X|` carries the final topology of its characteristic maps (`isOpen_iff_simplex`), so the
  characteristic maps assemble into a quotient map `Σ Δⁿ → |X|`, and `|X|` is compactly
  generated.
* The kification `k Y` (`KSpace Y`, the topology `TopologicalSpace.compactlyGenerated.{u}`) has the
  mapping property: a continuous map from a compactly generated space into `Y` is continuous into
  `k Y` (`continuous_toKSpace`).
* The coordinate map `c : |K × M| → k(|K| × |M|)` is a homeomorphism, natural in `K` and `M`
  (`cgwhProductHomeo`). Continuity of the inverse is tested on compact Hausdorff maps
  `h = (h₁, h₂) : T → |K| × |M|`; via the diagonal of `T` it reduces to continuity on
  `|K| × T` and `Δᵖ × |M|`, which follows from the prism homeomorphism by the product lemma for
  quotient maps with a locally compact factor.

The realization is Mathlib's `SSet.toTop`; the identification of `k(|K| × |M|)` with the product in the category of weak Hausdorff
compactly generated spaces is a separate statement.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace RealizationPiZero

variable {X : SSet.{u}}

lemma simplex_eq_map {n : ℕ} (x : X _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    simplex x t = SSet.toTop.map (SSet.yonedaEquiv.symm x) (stdSimplexHomeo n t) := by
  rw [simplex_apply]
  rfl

/-- `|X|` carries the final topology of its characteristic maps. -/
lemma isOpen_iff_simplex (s : Set |X|) :
    IsOpen s ↔ ∀ (n : ℕ) (x : X _⦋n⦌), IsOpen (simplex x ⁻¹' s) := by
  have hc := isColimitOfPreserves SSet.toTop.{u} (Presheaf.colimitOfRepresentable.{u} X)
  refine (TopCat.isOpen_iff_of_isColimit _ hc s).trans ?_
  have key : ∀ (n : ℕ) (x : X _⦋n⦌),
      IsOpen (SSet.toTop.map (SSet.yonedaEquiv.symm x) ⁻¹' s) ↔ IsOpen (simplex x ⁻¹' s) := by
    intro n x
    have e : simplex x ⁻¹' s =
        (stdSimplexHomeo n) ⁻¹' (SSet.toTop.map (SSet.yonedaEquiv.symm x) ⁻¹' s) := by
      ext t; simp only [Set.mem_preimage, simplex_eq_map]
    rw [e]
    exact (stdSimplexHomeo n).isOpen_preimage.symm
  constructor
  · intro h n x
    have := h (op (X.elementsMk (op ⦋n⦌) x))
    exact (key n x).1 this
  · intro h j
    obtain ⟨@⟨⟨n⟩, x⟩⟩ := j
    obtain ⟨n⟩ := n
    exact (key n x).2 (h n x)

/-- The total space of all characteristic maps. -/
abbrev Cells (X : SSet.{u}) := Σ i : (Σ n : ℕ, X _⦋n⦌), stdSimplex ℝ (Fin (i.1 + 1))

/-- The characteristic maps assembled. -/
noncomputable def cellMap (X : SSet.{u}) : Cells X → |X| := fun c => simplex c.1.2 c.2

lemma isQuotientMap_cellMap (X : SSet.{u}) : IsQuotientMap (cellMap X) := by
  refine (isQuotientMap_iff _).2 ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun s => ?_,
    fun z => ?_⟩
  · rw [isOpen_iff_simplex, isOpen_sigma_iff]
    exact ⟨fun h n x => h ⟨n, x⟩, fun h i => h i.1 i.2⟩
  · obtain ⟨n, x, t, rfl⟩ := exists_simplex z
    exact ⟨⟨⟨n, x⟩, t⟩, rfl⟩

lemma continuous_iff_simplex {Y : Type*} [TopologicalSpace Y] (g : |X| → Y) :
    Continuous g ↔ ∀ (n : ℕ) (x : X _⦋n⦌), Continuous (g ∘ simplex x) := by
  rw [(isQuotientMap_cellMap X).continuous_iff, continuous_sigma_iff]
  exact ⟨fun h n x => h ⟨n, x⟩, fun h i => h i.1 i.2⟩

/-- Realizations are compactly generated. -/
instance uCompactlyGeneratedSpace (X : SSet.{u}) : UCompactlyGeneratedSpace.{u} |X| := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun g hg => ?_
  rw [continuous_iff_simplex]
  intro n x
  let S : CompHaus.{u} := CompHaus.of (ULift.{u} (stdSimplex ℝ (Fin (n + 1))))
  have := hg S ⟨simplex x ∘ ULift.down, (simplex x).continuous.comp continuous_uliftDown⟩
  exact this.comp continuous_uliftUp

end RealizationPiZero

/-! ### Kification -/

/-- The kification `k Y`: the same set with the compactly generated topology. -/
def KSpace (Y : Type u) [TopologicalSpace Y] : Type u := Y

instance (Y : Type u) [TopologicalSpace Y] : TopologicalSpace (KSpace Y) :=
  TopologicalSpace.compactlyGenerated.{u} Y

/-- The identity `k Y → Y` is continuous. -/
lemma continuous_ofKSpace (Y : Type u) [TopologicalSpace Y] :
    @Continuous (KSpace Y) Y _ _ id :=
  continuous_from_compactlyGenerated (X := Y) (fun y : Y => y) fun _ g => g.continuous

/-- The mapping property of kification: continuous maps from compactly generated spaces into `Y`
are continuous into `k Y`. -/
lemma continuous_toKSpace {Z Y : Type u} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    [TopologicalSpace Y] (f : Z → Y) (hf : Continuous f) :
    @Continuous Z (KSpace Y) _ _ f := by
  refine continuous_from_uCompactlyGeneratedSpace (Y := KSpace Y) f fun S g => ?_
  let F : (Σ (i : (T : CompHaus.{u}) × C(T, Y)), i.fst) → KSpace Y := fun ⟨⟨_, i⟩, s⟩ ↦ i s
  have h1 : Continuous F := continuous_coinduced_rng
  exact h1.comp (continuous_sigmaMk (σ := fun i : (T : CompHaus.{u}) × C(T, Y) => i.fst)
    (i := ⟨S, (⟨f, hf⟩ : C(Z, Y)).comp g⟩))

namespace ProdSimplex

open RealizationPiZero

variable (K M : SSet.{u})

/-- The coordinate bijection `|K × M| ≃ |K| × |M|`. -/
@[irreducible] noncomputable def coordEquiv : |K ⊗ M| ≃ |K| × |M| :=
  Equiv.ofBijective _ (coord_bijective_all K M)

lemma coordEquiv_apply (z : |K ⊗ M|) : coordEquiv K M z = coord K M z := by
  unfold coordEquiv; rfl

lemma coord_naturality {K' M' : SSet.{u}} (f : K ⟶ K') (g : M ⟶ M') (z : |K ⊗ M|) :
    coord K' M' (SSet.toTop.map (f ⊗ₘ g) z) =
      Prod.map (SSet.toTop.map f) (SSet.toTop.map g) (coord K M z) := by
  unfold coord
  refine Prod.ext ?_ ?_
  · change SSet.toTop.map _ (SSet.toTop.map _ z) = SSet.toTop.map f (SSet.toTop.map _ z)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    simp
  · change SSet.toTop.map _ (SSet.toTop.map _ z) = SSet.toTop.map g (SSet.toTop.map _ z)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    simp

/-- The inverse on a pair of simplices is the realization of the product simplex. -/
lemma coordEquiv_symm_simplex {p q : ℕ} (x : K _⦋p⦌) (y : M _⦋q⦌)
    (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1))) :
    (coordEquiv K M).symm (simplex x s, simplex y t) =
      SSet.toTop.map (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
        ((prismHomeo p q).symm (stdSimplexHomeo p s, stdSimplexHomeo q t)) := by
  rw [Equiv.symm_apply_eq, coordEquiv_apply, coord_naturality, ← prismHomeo_apply, Homeomorph.apply_symm_apply, simplex_eq_map,
    simplex_eq_map]
  rfl

/-- The inverse on a product cell, as a function of the cell coordinates. -/
noncomputable def cellInv {p : ℕ} (x : K _⦋p⦌) (i : Σ n : ℕ, M _⦋n⦌)
    (a : stdSimplex ℝ (Fin (i.1 + 1)) × stdSimplex ℝ (Fin (p + 1))) : |K ⊗ M| :=
  SSet.toTop.map (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm i.2)
    ((prismHomeo p i.1).symm (stdSimplexHomeo p a.2, stdSimplexHomeo i.1 a.1))

lemma continuous_cellInv {p : ℕ} (x : K _⦋p⦌) (i : Σ n : ℕ, M _⦋n⦌) :
    Continuous (cellInv K M x i) :=
  (SSet.toTop.map _).hom.continuous.comp ((prismHomeo p i.1).symm.continuous.comp
    (((stdSimplexHomeo p).continuous.comp continuous_snd).prodMk
      ((stdSimplexHomeo i.1).continuous.comp continuous_fst)))

lemma continuous_coordEquiv_symm_simplex_left {p : ℕ} (x : K _⦋p⦌) :
    Continuous fun a : stdSimplex ℝ (Fin (p + 1)) × |M| =>
      (coordEquiv K M).symm (simplex x a.1, a.2) := by
  refine (isQuotientMap_cellMap M).continuous_lift_prod_right
    (g := fun a : stdSimplex ℝ (Fin (p + 1)) × |M| => (coordEquiv K M).symm (simplex x a.1, a.2))
    ?_
  have e : (fun b : stdSimplex ℝ (Fin (p + 1)) × Cells M =>
      (coordEquiv K M).symm (simplex x b.1, cellMap M b.2)) =
      (fun c : Σ i : (Σ n : ℕ, M _⦋n⦌), stdSimplex ℝ (Fin (i.1 + 1)) ×
          stdSimplex ℝ (Fin (p + 1)) => cellInv K M x c.1 c.2) ∘
        (Homeomorph.sigmaProdDistrib) ∘ Prod.swap := by
    funext ⟨s, ⟨⟨n, y⟩, t⟩⟩
    exact coordEquiv_symm_simplex K M x y s t
  rw [e]
  exact (continuous_sigma fun i => continuous_cellInv K M x i).comp
    (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

/-- The inverse with the first coordinate in a cell. -/
noncomputable def cellInv' (T : Type u) (h₂ : T → |M|) (i : Σ n : ℕ, K _⦋n⦌)
    (a : stdSimplex ℝ (Fin (i.1 + 1)) × T) : |K ⊗ M| :=
  (coordEquiv K M).symm (simplex i.2 a.1, h₂ a.2)

/-- Continuity of the inverse along a compact Hausdorff test space. -/
lemma continuous_coordEquiv_symm_prodMap (T : Type u) [TopologicalSpace T] [CompactSpace T]
    [T2Space T] (h₁ : C(T, |K|)) (h₂ : C(T, |M|)) :
    Continuous fun a : T × T => (coordEquiv K M).symm (h₁ a.1, h₂ a.2) := by
  let G : |K| × T → |K ⊗ M| := fun a => (coordEquiv K M).symm (a.1, h₂ a.2)
  have hG : Continuous G := by
    refine (isQuotientMap_cellMap K).continuous_lift_prod_left (g := G) ?_
    have e : (fun b : Cells K × T => G (cellMap K b.1, b.2)) =
        (fun c : Σ i : (Σ n : ℕ, K _⦋n⦌), stdSimplex ℝ (Fin (i.1 + 1)) × T =>
          cellInv' K M T h₂ c.1 c.2) ∘ (Homeomorph.sigmaProdDistrib) := by
      funext b
      obtain ⟨⟨⟨n, x⟩, s⟩, t⟩ := b
      rfl
    rw [e]
    refine Continuous.comp (continuous_sigma fun i => ?_) Homeomorph.sigmaProdDistrib.continuous
    show Continuous ((fun a : stdSimplex ℝ (Fin (i.1 + 1)) × |M| =>
      (coordEquiv K M).symm (simplex i.2 a.1, a.2)) ∘
      (fun a : stdSimplex ℝ (Fin (i.1 + 1)) × T => (a.1, h₂ a.2)))
    exact (continuous_coordEquiv_symm_simplex_left K M i.2).comp
      (continuous_fst.prodMk (h₂.continuous.comp continuous_snd))
  exact hG.comp ((h₁.continuous.comp continuous_fst).prodMk continuous_snd)

/-- **CGWH product comparison**: the coordinate map is a homeomorphism
`|K × M| ≃ₜ k(|K| × |M|)`. -/
noncomputable def cgwhProductHomeo : |K ⊗ M| ≃ₜ KSpace (|K| × |M|) where
  toEquiv := coordEquiv K M
  continuous_toFun := by
    have e : ⇑(coordEquiv K M) = coord K M := funext (coordEquiv_apply K M)
    change @Continuous _ (KSpace (|K| × |M|)) _ _ ⇑(coordEquiv K M)
    rw [e]
    exact continuous_toKSpace (Z := |K ⊗ M|) (Y := |K| × |M|) (coord K M) (continuous_coord K M)
  continuous_invFun := by
    refine continuous_from_compactlyGenerated (X := |K| × |M|) _ fun S h => ?_
    let h₁ : C(S, |K|) := ⟨fun s => (h s).1, (continuous_fst.comp h.continuous)⟩
    let h₂ : C(S, |M|) := ⟨fun s => (h s).2, (continuous_snd.comp h.continuous)⟩
    exact (continuous_coordEquiv_symm_prodMap K M S h₁ h₂).comp
      (continuous_id.prodMk continuous_id : Continuous fun s : S => (s, s))

@[simp] lemma cgwhProductHomeo_apply (z : |K ⊗ M|) :
    (cgwhProductHomeo K M z : |K| × |M|) = coord K M z := coordEquiv_apply K M z

/-- Naturality of the CGWH product comparison in both variables. -/
lemma cgwhProductHomeo_naturality {K' M' : SSet.{u}} (f : K ⟶ K') (g : M ⟶ M')
    (z : |K ⊗ M|) :
    (cgwhProductHomeo K' M' (SSet.toTop.map (f ⊗ₘ g) z) : |K'| × |M'|) =
      Prod.map (SSet.toTop.map f) (SSet.toTop.map g) (cgwhProductHomeo K M z : |K| × |M|) := by
  rw [cgwhProductHomeo_apply, cgwhProductHomeo_apply]
  exact coord_naturality K M f g z

end ProdSimplex

end StableAdams.GammaSpaceHomotopyTheory
