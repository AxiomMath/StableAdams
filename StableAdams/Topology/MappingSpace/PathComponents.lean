module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Connected.PathConnected
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# Path components of `k`-ified based mapping spaces

For pointed spaces `(X, x)`, `(Z, z)` with `X` a `k`-space, `C_*(X, Z)` is given the compact-open
subspace topology and then `k`-ified. Paths in it are exactly the homotopies `I × X → Z` fixing the
basepoint, so its path components are `[X, Z]_*`. For `Z = X`, the subspace of pointed homotopy
equivalences is a union of path components, and its path components are the invertible pointed
homotopy classes under composition.
-/

open Topology ContinuousMap

universe u v w

namespace StableAdams.ArithmeticFractureSquare.CompactTest

/-! ### The unit interval and `I × X` are `k`-spaces -/

/-- The unit interval is a `k`-space for the compact Hausdorff tests of any universe. -/
instance isGeneratedBy_unitInterval : IsGeneratedBy tests.{u} unitInterval :=
  have := isGeneratedBy_of_locallyCompact (ULift.{u} unitInterval)
  (Homeomorph.ulift (X := unitInterval)).isQuotientMap.isGeneratedBy

/-- For a `k`-space `X`, the ordinary product `I × X` is a `k`-space. -/
theorem isGeneratedBy_unitInterval_prod (X : Type v) [TopologicalSpace X]
    [IsGeneratedBy tests.{u} X] : IsGeneratedBy tests.{u} (unitInterval × X) :=
  have := isGeneratedBy_prod (X := X) (ULift.{u} unitInterval)
  ((Homeomorph.prodComm X (ULift.{u} unitInterval)).trans
    ((Homeomorph.ulift (X := unitInterval)).prodCongr (Homeomorph.refl X))).isQuotientMap.isGeneratedBy

/-- For a `k`-space `X`, a continuous path `I → C(X, Z)` (compact-open topology) uncurries to a
continuous map `I × X → Z`. -/
theorem continuous_uncurry_of_kSpace {X : Type v} {Z : Type w} [TopologicalSpace X]
    [TopologicalSpace Z] [IsGeneratedBy tests.{u} X] (γ : C(unitInterval, C(X, Z))) :
    Continuous fun p : unitInterval × X => γ p.1 p.2 := by
  have := isGeneratedBy_unitInterval_prod.{u} X
  rw [IsGeneratedBy.continuous_iff tests.{u}]
  intro K φ
  let φ₂ : C(tests K, X) := (ContinuousMap.snd).comp φ
  let ψ : tests K → C(tests K, Z) := fun k => (γ (φ k).1).comp φ₂
  have hψ : Continuous ψ :=
    (ContinuousMap.continuous_precomp φ₂).comp (γ.continuous.comp (continuous_fst.comp φ.continuous))
  exact continuous_eval.comp (hψ.prodMk continuous_id)

/-! ### The `k`-ified based mapping space -/

section Based

variable {X : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Z]

/-- Pointed maps `C_*(X, Z)` with the compact-open subspace topology. -/
abbrev PtMapSet (x : X) (z : Z) := {f : C(X, Z) // f x = z}

/-- `k C_*(X, Z)`: the compact-open based mapping space, `k`-ified. -/
abbrev PtMap (x : X) (z : Z) := kify.{u} (PtMapSet x z)

/-- A pointed map as a point of `k C_*(X, Z)`. -/
def ptMk {x : X} {z : Z} (f : PtMapSet x z) : PtMap.{u} x z := WithGeneratedByTopology.equiv.symm f

variable [IsGeneratedBy tests.{u} X] {x : X} {z : Z}

/-- Paths in `k C_*(X, Z)` from `f` to `g` are exactly the homotopies `I × X → Z` from `f` to `g`
fixing the basepoint. -/
def pathEquivHomotopyRel (f g : PtMapSet x z) :
    Path (ptMk.{u} f) (ptMk.{u} g) ≃ HomotopyRel f.1 g.1 {x} where
  toFun γ :=
    { toFun := fun p => (WithGeneratedByTopology.equiv (γ p.1)).1 p.2
      continuous_toFun := continuous_uncurry_of_kSpace.{u}
        ⟨fun t => (WithGeneratedByTopology.equiv (γ t)).1, continuous_subtype_val.comp
          (WithGeneratedByTopology.continuous_equiv.comp γ.continuous)⟩
      map_zero_left := fun y => by
        change (WithGeneratedByTopology.equiv (γ 0)).1 y = f.1 y
        rw [γ.source]
        rfl
      map_one_left := fun y => by
        change (WithGeneratedByTopology.equiv (γ 1)).1 y = g.1 y
        rw [γ.target]
        rfl
      prop' := fun t y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact (WithGeneratedByTopology.equiv (γ t)).2.trans f.2.symm }
  invFun H :=
    { toFun := fun t => ptMk ⟨H.curry t, (H.eq_fst t rfl).trans f.2⟩
      continuous_toFun := continuous_symm_comp (H.toHomotopy.curry.continuous.subtype_mk _)
      source' := congrArg ptMk (Subtype.ext (by ext; simp))
      target' := congrArg ptMk (Subtype.ext (by ext; simp)) }
  left_inv γ := rfl
  right_inv H := rfl

/-- Two points of `k C_*(X, Z)` are joined by a path iff they are pointed homotopic. -/
theorem joined_iff_homotopicRel (f g : PtMapSet x z) :
    Joined (ptMk.{u} f) (ptMk.{u} g) ↔ HomotopicRel f.1 g.1 {x} :=
  ⟨fun ⟨γ⟩ => ⟨pathEquivHomotopyRel f g γ⟩, fun ⟨H⟩ => ⟨(pathEquivHomotopyRel f g).symm H⟩⟩

variable (x z) in
/-- The pointed homotopy relation on `C_*(X, Z)`. -/
def ptHomotopySetoid : Setoid (PtMapSet x z) where
  r f g := HomotopicRel f.1 g.1 {x}
  iseqv := ⟨fun f => HomotopicRel.refl f.1, fun h => h.symm, fun h h' => h.trans h'⟩

variable (x z) in
/-- `[X, Z]_*`: pointed homotopy classes of pointed maps. -/
abbrev PtHomotopyClasses := Quotient (ptHomotopySetoid x z)

end Based

/-! ### Self maps: homotopy equivalences and invertible classes -/

section Self

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Composition of pointed self-maps. -/
def ptComp (f g : PtMapSet x x) : PtMapSet x x := ⟨f.1.comp g.1, by simp [g.2, f.2]⟩

/-- The identity pointed self-map. -/
def ptId (x : X) : PtMapSet x x := ⟨ContinuousMap.id X, rfl⟩

theorem homotopicRel_ptComp {f₀ f₁ g₀ g₁ : PtMapSet x x} (hf : HomotopicRel f₀.1 f₁.1 {x})
    (hg : HomotopicRel g₀.1 g₁.1 {x}) : HomotopicRel (ptComp f₀ g₀).1 (ptComp f₁ g₁).1 {x} := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  refine ⟨{ toHomotopy := F.toHomotopy.comp G.toHomotopy, prop' := fun t y hy => ?_ }⟩
  rw [Set.mem_singleton_iff] at hy
  subst hy
  change F (t, G (t, y)) = f₀.1 (g₀.1 y)
  rw [G.eq_fst t rfl, g₀.2, F.eq_fst t rfl]

/-- Pointed homotopy classes of pointed self-maps form a monoid under composition. -/
instance : Monoid (PtHomotopyClasses x x) where
  mul := Quotient.map₂ ptComp fun _ _ hf _ _ hg => homotopicRel_ptComp hf hg
  one := Quotient.mk _ (ptId x)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    rfl
  one_mul := by
    rintro ⟨a⟩
    rfl
  mul_one := by
    rintro ⟨a⟩
    rfl

theorem ptClass_mul (f g : PtMapSet x x) :
    (Quotient.mk _ f : PtHomotopyClasses x x) * Quotient.mk _ g = Quotient.mk _ (ptComp f g) :=
  rfl

theorem ptClass_one : (1 : PtHomotopyClasses x x) = Quotient.mk _ (ptId x) := rfl

variable [IsGeneratedBy tests.{u} X]

end Self

end StableAdams.ArithmeticFractureSquare.CompactTest
