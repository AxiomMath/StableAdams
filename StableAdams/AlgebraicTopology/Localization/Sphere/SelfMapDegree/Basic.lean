module

public import StableAdams.Topology.MappingSpace.PathComponents
public import StableAdams.Topology.Homotopy.Telescope.Basic
public import Mathlib.GroupTheory.MonoidLocalization.Basic
public import Mathlib.RingTheory.OreLocalization.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.TypeStar
public import StableAdams.RingTheory.Localization.Int.AddEndomorphism
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

@[expose] public section

/-!
# Degree of pointed self-maps: the abstract argument

The algebraic/homotopical core of the degree of homotopy classes of self-maps, stated for an
arbitrary pointed map `ℓ : X → Y`, a class `u ∈ π_n(X)` (`n = k + 2`) and a commutative ring `R`
whose additive endomorphisms are multiplications, under
two inputs:

* (representability + local-target universal property) the composite
  `[Y, Y]_* → [X, Y]_* → π_n(Y)`, `[f] ↦ (f ∘ ℓ)_*(u)`, is bijective — given by
  `restrictAlong ℓ` and `evalAt u` being bijective;
* (normalized coordinate) an additive isomorphism `c : π_n(Y) ≃+ R` with `c(ℓ_* u) = 1`.

Here `[Y, Y]_*` is `PtEnd y₀`, the pointed homotopy classes `CompactTest.PtHomotopyClasses y₀ y₀`
(Mathlib `HomotopicRel` rel the basepoint), with its monoid structure under composition. The
concrete sphere instance discharges both inputs (`StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree`).
-/

open StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree

/-! ### Pointed homotopy classes: postcomposition, precomposition, composition -/

section Classes

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  {Z : Type*} [TopologicalSpace Z]

/-- Precomposition of a homotopy rel a point with a pointed map. -/
theorem homotopicRel_precomp {f g : C(Y, Z)} {y₀ : Y} (h : f.HomotopicRel g {y₀})
    (φ : C(X, Y)) {x₀ : X} (hφ : φ x₀ = y₀) :
    (f.comp φ).HomotopicRel (g.comp φ) {x₀} := by
  obtain ⟨K⟩ := h
  refine ⟨⟨K.toHomotopy.compContinuousMap φ, fun t x hx => ?_⟩⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  change K (t, φ x) = f (φ x)
  rw [hφ]
  exact K.eq_fst t rfl

/-- Composition of pointed homotopies. -/
theorem homotopicRel_comp {x₀ : X} {y₀ : Y} {g g' : C(Y, Z)} {f f' : C(X, Y)}
    (hf0 : f' x₀ = y₀) (hg : g.HomotopicRel g' {y₀}) (hf : f.HomotopicRel f' {x₀}) :
    (g.comp f).HomotopicRel (g'.comp f') {x₀} :=
  (hf.comp_continuousMap g).trans (homotopicRel_precomp hg f' hf0)

/-- `[X, Z]_* → π_n(Z)`, `[a] ↦ a_*(u)`. -/
def evalAt {n : ℕ} {x₀ : X} (u : π_ n X x₀) (z₀ : Z) : PtHomotopyClasses x₀ z₀ → π_ n Z z₀ :=
  Quotient.lift (fun a : PtMapSet x₀ z₀ => HomotopyGroup.map a.1 a.2 u)
    fun a _ (h : a.1.HomotopicRel _ _) =>
      congrFun (HomotopyGroup.map_eq_of_homotopicRel a.2 (Set.mem_singleton _) h) _

theorem evalAt_mk {n : ℕ} {x₀ : X} (u : π_ n X x₀) (z₀ : Z) (a : PtMapSet x₀ z₀) :
    evalAt u z₀ ⟦a⟧ = HomotopyGroup.map a.1 a.2 u := rfl

/-- Restriction `[Y, Z]_* → [X, Z]_*` along a pointed map `ℓ`, `[g] ↦ [g ∘ ℓ]`. -/
def restrictAlong {x₀ : X} {y₀ : Y} (ℓ : C(X, Y)) (hℓ : ℓ x₀ = y₀) (z₀ : Z) :
    PtHomotopyClasses y₀ z₀ → PtHomotopyClasses x₀ z₀ :=
  Quotient.map (fun g => ⟨g.1.comp ℓ, by simp [hℓ, g.2]⟩)
    fun _ _ h => homotopicRel_precomp h ℓ hℓ

theorem restrictAlong_mk {x₀ : X} {y₀ : Y} (ℓ : C(X, Y)) (hℓ : ℓ x₀ = y₀) (z₀ : Z)
    (g : PtMapSet y₀ z₀) :
    restrictAlong ℓ hℓ z₀ ⟦g⟧ = ⟦⟨g.1.comp ℓ, by simp [hℓ, g.2]⟩⟧ := rfl

end Classes

/-! ### The monoid `[Y, Y]_*` -/

variable {Y : Type*} [TopologicalSpace Y]

/-- `[Y, Y]_*`, pointed homotopy classes of pointed self-maps, a monoid under composition. -/
def PtEnd (y₀ : Y) : Type _ := PtHomotopyClasses y₀ y₀

namespace PtEnd

variable {y₀ : Y}

/-- The class of a pointed self-map. -/
def mk (f : PtMapSet y₀ y₀) : PtEnd y₀ := (⟦f⟧ : PtHomotopyClasses y₀ y₀)

/-- Composition of pointed self-maps. -/
def compMap (g f : PtMapSet y₀ y₀) : PtMapSet y₀ y₀ := ⟨g.1.comp f.1, by simp [f.2, g.2]⟩

/-- The identity pointed self-map. -/
def idMap (y₀ : Y) : PtMapSet y₀ y₀ := ⟨ContinuousMap.id Y, rfl⟩

instance : Mul (PtEnd y₀) :=
  ⟨Quotient.map₂ (sa := ptHomotopySetoid y₀ y₀) (sb := ptHomotopySetoid y₀ y₀)
    (sc := ptHomotopySetoid y₀ y₀) compMap
    fun _ _ (hg : ContinuousMap.HomotopicRel _ _ _) _ f' (hf : ContinuousMap.HomotopicRel _ _ _) =>
      homotopicRel_comp f'.2 hg hf⟩

instance : One (PtEnd y₀) := ⟨mk (idMap y₀)⟩

theorem mk_mul_mk (g f : PtMapSet y₀ y₀) : mk g * mk f = mk (compMap g f) := rfl

theorem one_def : (1 : PtEnd y₀) = mk (idMap y₀) := rfl

theorem ind {P : PtEnd y₀ → Prop} (h : ∀ f, P (mk f)) (a : PtEnd y₀) : P a :=
  Quotient.inductionOn (s := ptHomotopySetoid y₀ y₀) a h

theorem mk_eq_mk_iff (f g : PtMapSet y₀ y₀) : mk f = mk g ↔ f.1.HomotopicRel g.1 {y₀} :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

instance : Monoid (PtEnd y₀) where
  mul_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind; rfl
  one_mul a := by induction a using ind; rfl
  mul_one a := by induction a using ind; rfl

/-- A class is a unit iff a representative has a pointed homotopy inverse. -/
theorem isUnit_mk_iff (f : PtMapSet y₀ y₀) :
    IsUnit (mk f) ↔ ∃ g : PtMapSet y₀ y₀, (g.1.comp f.1).HomotopicRel (ContinuousMap.id Y) {y₀} ∧
      (f.1.comp g.1).HomotopicRel (ContinuousMap.id Y) {y₀} := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨b, h1, h2⟩
    induction b using ind with | h g => ?_
    exact ⟨g, (mk_eq_mk_iff (compMap g f) (idMap y₀)).1 h2,
      (mk_eq_mk_iff (compMap f g) (idMap y₀)).1 h1⟩
  · rintro ⟨g, h1, h2⟩
    exact ⟨mk g, (mk_eq_mk_iff (compMap f g) (idMap y₀)).2 h2,
      (mk_eq_mk_iff (compMap g f) (idMap y₀)).2 h1⟩

/-- A class is a unit iff a representative is (the forward map of) a based homotopy
self-equivalence. -/
theorem isUnit_mk_iff_basedHomotopyEquiv (f : PtMapSet y₀ y₀) :
    IsUnit (mk f) ↔ ∃ e : Telescope.BasedHomotopyEquiv Y Y y₀ y₀, e.toFun = f.1 := by
  rw [isUnit_mk_iff]
  constructor
  · rintro ⟨g, ⟨h1⟩, ⟨h2⟩⟩
    exact ⟨⟨f.1, g.1, f.2, g.2, h1, h2⟩, rfl⟩
  · rintro ⟨e, he⟩
    refine ⟨⟨e.invFun, e.inv_map_base⟩, ?_, ?_⟩
    · rw [← he]; exact ⟨e.left⟩
    · rw [← he]; exact ⟨e.right⟩

end PtEnd

/-! ### Additive endomorphisms of rings isomorphic to `S⁻¹ℤ` -/

/-- Every additive endomorphism of a ring `R ≅ S⁻¹ℤ` is multiplication by its value at `1`
(the case of `S⁻¹ℤ`, transported along the ring isomorphism). -/
theorem addMonoidHom_apply_eq_mul {S : Submonoid ℤ} {R : Type*} [CommRing R]
    (e : Localization S ≃+* R) (φ : R →+ R) (r : R) : φ r = r * φ 1 := by
  let ψ : Localization S →+ Localization S :=
    (e.symm.toAddEquiv.toAddMonoidHom.comp φ).comp e.toAddEquiv.toAddMonoidHom
  have h := LocalizationCalculus.localized_ring_additive_endomorphism S ψ (e.symm r)
  have h' : e (ψ (e.symm r)) = e (e.symm r * ψ 1) := congrArg e h
  simp only [ψ, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, map_mul, RingEquiv.apply_symm_apply,
    map_one] at h'
  simpa using h'

/-! ### The abstract degree -/

section Degree

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {y₀ : Y} {k : ℕ}
  (u : π_ (k + 2) X x₀) (ℓ : C(X, Y)) (hℓ : ℓ x₀ = y₀)
  {R : Type*} [CommRing R] (c : Additive (π_ (k + 2) Y y₀) ≃+ R)

/-- The induced additive map `f_* : π_n(Y) → π_n(Y)` of a pointed self-map. -/
def piEnd (f : PtMapSet y₀ y₀) : Additive (π_ (k + 2) Y y₀) →+ Additive (π_ (k + 2) Y y₀) :=
  MonoidHom.toAdditive (HomotopyGroup.mapHom f.1 f.2)

theorem piEnd_apply (f : PtMapSet y₀ y₀) (a : π_ (k + 2) Y y₀) :
    piEnd f (Additive.ofMul a) = Additive.ofMul (HomotopyGroup.map f.1 f.2 a) := rfl

/-- **The degree** `deg [f] = c(f_*(ℓ_* u))`. -/
def deg : PtEnd y₀ → R := fun a =>
  c (Additive.ofMul (evalAt (HomotopyGroup.map ℓ hℓ u) y₀ a))

theorem deg_mk (f : PtMapSet y₀ y₀) :
    deg u ℓ hℓ c (PtEnd.mk f) =
      c (Additive.ofMul (HomotopyGroup.map f.1 f.2 (HomotopyGroup.map ℓ hℓ u))) := rfl

/-- `deg = c ∘ (u-evaluation) ∘ (restriction along ℓ)`. -/
theorem deg_eq_comp (a : PtEnd y₀) :
    deg u ℓ hℓ c a = c (Additive.ofMul (evalAt u y₀ (restrictAlong ℓ hℓ y₀ a))) := by
  induction a using PtEnd.ind with
  | h f =>
    change c (Additive.ofMul (HomotopyGroup.map f.1 f.2 (HomotopyGroup.map ℓ hℓ u))) = _
    rw [HomotopyGroup.map_comp_apply]
    rfl

variable {u ℓ hℓ c}

theorem bijective_deg (hres : Function.Bijective (restrictAlong ℓ hℓ y₀))
    (hev : Function.Bijective (evalAt u y₀)) : Function.Bijective (deg u ℓ hℓ c) := by
  have : deg u ℓ hℓ c = c ∘ Additive.ofMul ∘ evalAt u y₀ ∘ restrictAlong ℓ hℓ y₀ :=
    funext (deg_eq_comp u ℓ hℓ c)
  rw [this]
  exact c.bijective.comp (Additive.ofMul.bijective.comp (hev.comp hres))

theorem deg_one (hc : c (Additive.ofMul (HomotopyGroup.map ℓ hℓ u)) = 1) :
    deg u ℓ hℓ c 1 = 1 := by
  rw [PtEnd.one_def, deg_mk]
  exact (congrArg (fun z => c (Additive.ofMul z))
    (HomotopyGroup.map_id_apply (HomotopyGroup.map ℓ hℓ u))).trans hc

/-- `g_*` is multiplication by `deg g` in the coordinate `c`. -/
theorem c_piEnd (hR : ∀ (φ : R →+ R) (r : R), φ r = r * φ 1)
    (hc : c (Additive.ofMul (HomotopyGroup.map ℓ hℓ u)) = 1) (g : PtMapSet y₀ y₀)
    (b : Additive (π_ (k + 2) Y y₀)) :
    c (piEnd g b) = c b * deg u ℓ hℓ c (PtEnd.mk g) := by
  let φ : R →+ R :=
    (c.toAddMonoidHom.comp (piEnd g)).comp c.symm.toAddMonoidHom
  have h1 : c.symm 1 = Additive.ofMul (HomotopyGroup.map ℓ hℓ u) := by
    rw [AddEquiv.symm_apply_eq, hc]
  have hφ1 : φ 1 = deg u ℓ hℓ c (PtEnd.mk g) := by
    change c (piEnd g (c.symm 1)) = _
    rw [h1, piEnd_apply]
    rfl
  have := hR φ (c b)
  rw [hφ1] at this
  simpa [φ] using this

theorem deg_mul (hR : ∀ (φ : R →+ R) (r : R), φ r = r * φ 1)
    (hc : c (Additive.ofMul (HomotopyGroup.map ℓ hℓ u)) = 1) (a b : PtEnd y₀) :
    deg u ℓ hℓ c (a * b) = deg u ℓ hℓ c a * deg u ℓ hℓ c b := by
  induction a using PtEnd.ind with | h g => ?_
  induction b using PtEnd.ind with | h f => ?_
  rw [PtEnd.mk_mul_mk, deg_mk]
  change c (Additive.ofMul (HomotopyGroup.map (g.1.comp f.1) _ _)) = _
  rw [← HomotopyGroup.map_comp_apply (hf := f.2) (hg := g.2)]
  change c (piEnd g (Additive.ofMul (HomotopyGroup.map f.1 f.2 _))) = _
  rw [c_piEnd hR hc, mul_comm]
  rfl

/-- The degree as a monoid isomorphism `[Y, Y]_* ≃* R`. -/
def degEquiv (hR : ∀ (φ : R →+ R) (r : R), φ r = r * φ 1)
    (hc : c (Additive.ofMul (HomotopyGroup.map ℓ hℓ u)) = 1)
    (hres : Function.Bijective (restrictAlong ℓ hℓ y₀))
    (hev : Function.Bijective (evalAt u y₀)) : PtEnd y₀ ≃* R :=
  MulEquiv.ofBijective (MonoidHom.mk ⟨deg u ℓ hℓ c, deg_one hc⟩ (deg_mul hR hc))
    (bijective_deg hres hev)

end Degree

end StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree
