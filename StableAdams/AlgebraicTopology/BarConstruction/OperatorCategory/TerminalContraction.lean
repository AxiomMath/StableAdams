module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.TotalBar
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.NatTransHomotopySmallCategory
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The representable-bar terminal contraction over a base simplex (degreewise)

* `nerve_weak_of_reflection`: if `ρ : A ⥤ B` has a section `s` (`s ⋙ ρ = 𝟭`) and a transformation
  `𝟭 ⟶ ρ ⋙ s`, then `N ρ` is a Kan–Quillen weak equivalence (`nerveHomotopy` and
  `isWeakEquivalence_of_deformation`); so is `N s` by two-out-of-three.
* For a base simplex `τ : [r] → B` and a degree `m`, `RObj X τ m` is the degree-`m` row of the representable bar
  `B(D_τ(-, r), D_τ, X)`: objects `(i, x, g)` with `x ∈ X(τ i)_m` and an operator `g : τ i → τ r` tagged
  `τ(i → r)`; arrows `i ≤ j` with an operator `f` tagged `τ(i → j)`, `f · x = y`, `g = h ∘ f`.
* `augR : RObj ⥤ Discrete X(τ r)_m`, `(i, x, g) ↦ g · x` (the augmentation: full composite and action), its section
  `secR`, `y ↦ (r, y, 1)` (length-zero identity), with `secR ⋙ augR = 𝟭`, and the actual terminal transformation
  `𝟭 ⟶ augR ⋙ secR` whose component at `(i, x, g)` is `g` itself (`termR`). No operator of `τ` is chosen.
* `augR_weak`: hence the augmentation and the section are weak on nerves in every degree `m`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

/-- **A reflection onto a retract is weak on nerves.** -/
theorem nerve_weak_of_reflection {A B : Type u} [Category.{u} A] [Category.{u} B] (ρ : A ⥤ B) (s : B ⥤ A)
    (hs : s ⋙ ρ = 𝟭 B) (η : 𝟭 A ⟶ ρ ⋙ s) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (nerveMap ρ) ∧ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (nerveMap s) := by
  have hsρ : nerveMap s ≫ nerveMap ρ = 𝟙 _ := by
    change nerveMap (s ⋙ ρ) = _
    rw [hs]; rfl
  have hρ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (nerveMap ρ) :=
    StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.DeltaComma.isWeakEquivalence_of_deformation (nerveMap ρ) (nerveMap s) hsρ
      (StableAdams.GammaSpaceHomotopyTheory.NerveNatTransHomotopy.nerveHomotopy η) (StableAdams.GammaSpaceHomotopyTheory.NerveNatTransHomotopy.ι₀_nerveHomotopy η)
      (StableAdams.GammaSpaceHomotopyTheory.NerveNatTransHomotopy.ι₁_nerveHomotopy η)
  refine ⟨hρ, ?_⟩
  have hid : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (nerveMap s ≫ nerveMap ρ) := by
    rw [hsρ]; exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hρ hid

variable {B : Type u} [Category.{u} B] {D : DegCat B} (X : DMod D) {r : ℕ} (τ : ComposableArrows B r) (m : ℕ)

/-- An object of the degree-`m` representable bar row over `τ`. -/
structure RObj where
  /-- the base vertex -/
  i : Fin (r + 1)
  /-- the value -/
  x : (X.X (τ.obj i)).obj (op ⦋m⦌)
  /-- the operator to the last vertex -/
  g : D.H m (τ.obj i) (τ.obj (Fin.last r))
  hg : D.tag g = τ.map (homOfLE (Fin.le_last i))

variable {X τ m}

/-- An arrow of the degree-`m` representable bar row over `τ`. -/
@[ext]
structure RHom (a b : RObj X τ m) where
  le : a.i ≤ b.i
  /-- the operator -/
  f : D.H m (τ.obj a.i) (τ.obj b.i)
  hf : D.tag f = τ.map (homOfLE le)
  hx : X.act f a.x = b.x
  hgf : D.comp f b.g = a.g

lemma τ_map_le_comp {i j k : Fin (r + 1)} (h : i ≤ j) (h' : j ≤ k) :
    τ.map (homOfLE h) ≫ τ.map (homOfLE h') = τ.map (homOfLE (h.trans h')) := by
  rw [← τ.map_comp]; rfl

instance : Category.{u} (RObj X τ m) where
  Hom a b := RHom a b
  id a := ⟨le_refl _, D.ident m _, by rw [D.tag_ident, ← τ.map_id]; rfl, X.act_ident _, D.id_comp _⟩
  comp {a b c} φ ψ := ⟨φ.le.trans ψ.le, D.comp φ.f ψ.f, by rw [D.tag_comp, φ.hf, ψ.hf, τ_map_le_comp],
    by rw [X.act_comp, φ.hx, ψ.hx], by rw [D.assoc, ψ.hgf, φ.hgf]⟩
  id_comp φ := RHom.ext (D.id_comp _)
  comp_id φ := RHom.ext (D.comp_id _)
  assoc φ ψ χ := RHom.ext (D.assoc _ _ _)

variable (X τ m)

/-- The last-fibre value set `X(τ r)_m`, as a discrete category. -/
abbrev LastD := Discrete ((X.X (τ.obj (Fin.last r))).obj (op ⦋m⦌))

/-- The section object `(r, y, 1)`. -/
def secObj (y : (X.X (τ.obj (Fin.last r))).obj (op ⦋m⦌)) : RObj X τ m :=
  ⟨Fin.last r, y, D.ident m _, by rw [D.tag_ident, ← τ.map_id]; rfl⟩

/-- **The augmentation** `(i, x, g) ↦ g · x`. -/
def augR : RObj X τ m ⥤ LastD X τ m where
  obj a := ⟨X.act a.g a.x⟩
  map {a b} φ := Discrete.eqToHom (by rw [← φ.hgf, X.act_comp, φ.hx])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- **The section** `y ↦ (r, y, 1)`. -/
def secR : LastD X τ m ⥤ RObj X τ m where
  obj y := secObj X τ m y.as
  map f := eqToHom (by rw [Discrete.eq_of_hom f])
  map_id _ := rfl
  map_comp f g := by simp

lemma secR_augR : secR X τ m ⋙ augR X τ m = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun y => by
      exact Discrete.ext (X.act_ident (q := m) y.as)) fun _ _ _ => Subsingleton.elim _ _

lemma eqToHom_secObj_f {y y' : (X.X (τ.obj (Fin.last r))).obj (op ⦋m⦌)} (h : secObj X τ m y = secObj X τ m y') :
    (eqToHom h : secObj X τ m y ⟶ secObj X τ m y').f = D.ident m _ := by
  have hy : y = y' := eq_of_heq (congr_arg_heq RObj.x h)
  subst hy
  rfl

lemma secR_map_f {y y' : LastD X τ m} (f : y ⟶ y') : ((secR X τ m).map f).f = D.ident m _ :=
  eqToHom_secObj_f X τ m (congrArg (secObj X τ m) (Discrete.eq_of_hom f))

/-- **The actual terminal transformation**: at `(i, x, g)` the arrow `g : (i, x, g) → (r, g·x, 1)`. -/
def termR : 𝟭 (RObj X τ m) ⟶ augR X τ m ⋙ secR X τ m where
  app a := (⟨Fin.le_last a.i, a.g, a.hg, rfl, D.comp_id a.g⟩ : RHom a (secObj X τ m (X.act a.g a.x)))
  naturality {a b} φ := by
    apply RHom.ext
    change D.comp φ.f b.g = D.comp a.g ((secR X τ m).map ((augR X τ m).map φ)).f
    rw [φ.hgf]
    rw [secR_map_f]
    exact (D.comp_id a.g).symm

/-- **The augmentation of the degree-`m` representable bar row is weak** (and so is its section). -/
theorem augR_weak :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (nerveMap (augR X τ m)) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (nerveMap (secR X τ m)) :=
  nerve_weak_of_reflection (augR X τ m) (secR X τ m) (secR_augR X τ m) (termR X τ m)

end StableAdams.SectionedFibrationClassification.OpRec
