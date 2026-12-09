module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre of the singular map is the singular complex of the fibre

For a map of spaces `p : E ⟶ B`
and a point `b : B` (a vertex `y` of `Sing B` with underlying point `b`), the simplicial fibre
`fibre (Sing p) y` of `StableAdams.GammaSpaceHomotopyTheory.KanQuillen` is `Sing (p⁻¹ b)`: the singular simplices of `E` lying
over the constant simplex at `b` are those landing in `p⁻¹ b`. The identification is natural in
commutative squares of spaces (in particular in maps of fibrations).

No fibration hypothesis is needed.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSingularTransport

open StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-- The topological fibre `p⁻¹ b`. -/
abbrev fiberTop (b : B) : TopCat.{u} := TopCat.of (p.hom ⁻¹' {b})

/-- The inclusion of the topological fibre. -/
abbrev fiberTopι (b : B) : fiberTop p b ⟶ E := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

lemma fiberTopι_comp (b : B) : fiberTopι p b ≫ p = TopCat.const b := by
  ext x
  exact x.2

lemma toSSetObjEquiv_const_app (y : (TopCat.toSSet.obj B) _⦋0⦌) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj E).obj n) (z) :
    B.toSSetObjEquiv n ((SSet.const y : TopCat.toSSet.obj E ⟶ _).app n σ) z =
      TopCat.toSSetObj₀Equiv y := by
  rw [TopCat.toSSetObj₀Equiv_apply]
  change B.toSSetObjEquiv _ y _ = _
  congr 1
  exact Subsingleton.elim _ _

/-- The singular simplices over a vertex `y` with underlying point `b` are exactly those whose
image lies in `p⁻¹ b`. -/
lemma mem_fibre_toSSet_iff (y : (TopCat.toSSet.obj B) _⦋0⦌) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj E).obj n) :
    σ ∈ (fibre (TopCat.toSSet.map p) y).obj n ↔
      ∀ z, p (E.toSSetObjEquiv n σ z) = TopCat.toSSetObj₀Equiv y := by
  rw [mem_fibre_iff]
  constructor
  · intro h z
    have := congrArg (fun τ => B.toSSetObjEquiv n τ z) h
    exact this.trans (toSSetObjEquiv_const_app y σ z)
  · intro h
    apply (B.toSSetObjEquiv n).injective
    ext z
    exact (h z).trans (toSSetObjEquiv_const_app y σ z).symm

variable {p}

/-- The comparison `Sing (p⁻¹ b) ⟶ fibre (Sing p) y`, for a vertex `y` over `b`. -/
def toFibre (y : (TopCat.toSSet.obj B) _⦋0⦌) (b : B) (hb : TopCat.toSSetObj₀Equiv y = b) :
    TopCat.toSSet.obj (fiberTop p b) ⟶ (fibre (TopCat.toSSet.map p) y : SSet.{u}) :=
  liftFibre y (TopCat.toSSet.map (fiberTopι p b)) (by
    rw [← Functor.map_comp, fiberTopι_comp, TopCat.toSSet_map_const]
    congr 1
    rw [← hb, Equiv.symm_apply_apply])

@[reassoc (attr := simp)]
lemma toFibre_ι (y : (TopCat.toSSet.obj B) _⦋0⦌) (b : B) (hb : TopCat.toSSetObj₀Equiv y = b) :
    toFibre y b hb ≫ (fibre (TopCat.toSSet.map p) y).ι = TopCat.toSSet.map (fiberTopι p b) :=
  rfl

instance isIso_toFibre (y : (TopCat.toSSet.obj B) _⦋0⦌) (b : B)
    (hb : TopCat.toSSetObj₀Equiv y = b) : IsIso (toFibre (p := p) y b hb) := by
  suffices ∀ n, IsIso ((toFibre (p := p) y b hb).app n) from NatIso.isIso_of_isIso_app _
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro σ τ h
    have h' := congrArg Subtype.val h
    apply ((fiberTop p b).toSSetObjEquiv n).injective
    ext z
    have := congrArg (fun ρ => E.toSSetObjEquiv n ρ z) h'
    exact this
  · rintro ⟨σ, hσ⟩
    rw [mem_fibre_toSSet_iff, hb] at hσ
    refine ⟨((fiberTop p b).toSSetObjEquiv n).symm
      ⟨fun z => ⟨E.toSSetObjEquiv n σ z, hσ z⟩, by fun_prop⟩, ?_⟩
    apply Subtype.ext
    apply (E.toSSetObjEquiv n).injective
    rfl

/-- **(B2)** The fibre of `Sing p` over a vertex `y` with underlying point `b` is `Sing (p⁻¹ b)`. -/
def fibreIso (y : (TopCat.toSSet.obj B) _⦋0⦌) (b : B) (hb : TopCat.toSSetObj₀Equiv y = b) :
    TopCat.toSSet.obj (fiberTop p b) ≅ (fibre (TopCat.toSSet.map p) y : SSet.{u}) :=
  asIso (toFibre y b hb)

@[reassoc (attr := simp)]
lemma fibreIso_hom_ι (y : (TopCat.toSSet.obj B) _⦋0⦌) (b : B)
    (hb : TopCat.toSSetObj₀Equiv y = b) :
    (fibreIso y b hb).hom ≫ (fibre (TopCat.toSSet.map p) y).ι =
      TopCat.toSSet.map (fiberTopι p b) :=
  rfl

/-- **(B2) at a point**: `fibre (Sing p) b ≅ Sing (p⁻¹ b)`, with `b` regarded as a vertex. -/
def fibreIsoPoint (b : B) :
    (fibre (TopCat.toSSet.map p) (TopCat.toSSetObj₀Equiv.symm b) : SSet.{u}) ≅
      TopCat.toSSet.obj (fiberTop p b) :=
  (fibreIso _ b (Equiv.apply_symm_apply _ _)).symm

/-! ### Naturality -/

variable {E' B' : TopCat.{u}} {p' : E' ⟶ B'} (φ : E ⟶ E') (g : B ⟶ B') (w : φ ≫ p' = p ≫ g)

include w in
lemma maps_fiber (b : B) (x : fiberTop p b) : p' (φ x.1) = g b := by
  have := ConcreteCategory.congr_hom w x.1
  simp only [ConcreteCategory.comp_apply] at this
  rw [this, x.2.out]

/-- The map of topological fibres induced by a commutative square. -/
def fiberTopMap (b : B) : fiberTop p b ⟶ fiberTop p' (g b) :=
  TopCat.ofHom ⟨fun x => ⟨φ x.1, maps_fiber φ g w b x⟩, by fun_prop⟩

@[reassoc (attr := simp)]
lemma fiberTopMap_ι (b : B) : fiberTopMap φ g w b ≫ fiberTopι p' (g b) = fiberTopι p b ≫ φ :=
  rfl

/-- The map of simplicial fibres induced by a commutative square of simplicial sets. -/
def fibreMap {X Y X' Y' : SSet.{u}} {q : X ⟶ Y} {q' : X' ⟶ Y'} (ψ : X ⟶ X') (h : Y ⟶ Y')
    (hw : ψ ≫ q' = q ≫ h) (y : Y _⦋0⦌) (y' : Y' _⦋0⦌) (hy : h.app _ y = y') :
    (fibre q y : SSet.{u}) ⟶ (fibre q' y' : SSet.{u}) :=
  liftFibre y' ((fibre q y).ι ≫ ψ) (by
    rw [Category.assoc, hw, fibre_ι_comp_assoc, SSet.const_comp, hy])

@[reassoc (attr := simp)]
lemma fibreMap_ι {X Y X' Y' : SSet.{u}} {q : X ⟶ Y} {q' : X' ⟶ Y'} (ψ : X ⟶ X') (h : Y ⟶ Y')
    (hw : ψ ≫ q' = q ≫ h) (y : Y _⦋0⦌) (y' : Y' _⦋0⦌) (hy : h.app _ y = y') :
    fibreMap ψ h hw y y' hy ≫ (fibre q' y').ι = (fibre q y).ι ≫ ψ :=
  rfl

include w in
lemma toSSet_map_comm : TopCat.toSSet.map φ ≫ TopCat.toSSet.map p' =
    TopCat.toSSet.map p ≫ TopCat.toSSet.map g := by
  rw [← Functor.map_comp, w, Functor.map_comp]

/-- **(B2) naturality**: the fibre identification commutes with the maps induced by a
commutative square `φ ≫ p' = p ≫ g`. -/
lemma fibreIso_naturality (y : (TopCat.toSSet.obj B) _⦋0⦌) (b : B)
    (hb : TopCat.toSSetObj₀Equiv y = b) (y' : (TopCat.toSSet.obj B') _⦋0⦌)
    (hy : (TopCat.toSSet.map g).app _ y = y') (hb' : TopCat.toSSetObj₀Equiv y' = g b) :
    TopCat.toSSet.map (fiberTopMap φ g w b) ≫ (fibreIso y' (g b) hb').hom =
      (fibreIso y b hb).hom ≫ fibreMap (TopCat.toSSet.map φ) (TopCat.toSSet.map g)
        (toSSet_map_comm φ g w) y y' hy := by
  rw [← cancel_mono (fibre (TopCat.toSSet.map p') y').ι, Category.assoc, Category.assoc,
    fibreIso_hom_ι, fibreMap_ι, fibreIso_hom_ι_assoc, ← Functor.map_comp, ← Functor.map_comp,
    fiberTopMap_ι]

end StableAdams.ArithmeticFractureSquare.SerreSingularTransport
