module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.HomCube
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Faces of cubes

The coordinate faces `{t_w = ε}` of `(Δ[1])^ι`, the boundary `∂Q`, and the cubical horn
`H_k = ⋃_w {t_w = 1} ∪ ⋃_{w ≠ k} {t_w = 0}`. The positive face `t_c = 1` of `(Δ[1])^{(a, b)}` is the
image of `glue`, and the negative face `t_w = 0` is the image of the direct image along an injective
map missing exactly `w`; both are isomorphisms onto these faces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CubeNerve

universe v u

open SSet

/-! ### Coordinate faces -/

section Faces

variable {ι : Type v}

/-- **The coordinate face** `{t_w = ε}`. -/
def face (w : ι) (ε : Fin 2) : (Cube ι).Subcomplex where
  obj U := {x | cv x w = cst ε U}
  map {U V} θ x hx := by
    change (Δ[1] : SSet.{v}).map θ (cv x w) = cst ε V
    rw [show cv x w = cst ε U from hx]
    rfl

lemma mem_face {w : ι} {ε : Fin 2} {U : SimplexCategoryᵒᵖ} (x : (Cube ι).obj U) :
    x ∈ (face w ε).obj U ↔ cv x w = cst ε U := Iff.rfl

/-- **The boundary** `∂Q`: the union of all coordinate faces (empty for `ι` empty). -/
def bd (ι : Type v) : (Cube ι).Subcomplex := ⨆ p : ι × Fin 2, face p.1 p.2

/-- **The cubical horn** `H_k`: all faces except `t_k = 0`. -/
def hornK (k : ι) : (Cube ι).Subcomplex := (⨆ w, face w 1) ⊔ ⨆ w : {w : ι // w ≠ k}, face w.1 0

lemma mem_hornK (k : ι) {U : SimplexCategoryᵒᵖ} (x : (Cube ι).obj U) :
    x ∈ (hornK k).obj U ↔ (∃ w, cv x w = cst 1 U) ∨ ∃ w, w ≠ k ∧ cv x w = cst 0 U := by
  change (x ∈ (⨆ w, face w 1 : (Cube ι).Subcomplex).obj U ∨
    x ∈ (⨆ w : {w : ι // w ≠ k}, face w.1 0 : (Cube ι).Subcomplex).obj U) ↔ _
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro (⟨w, hw⟩ | ⟨⟨w, hwk⟩, hw⟩)
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr ⟨w, hwk, hw⟩
  · rintro (⟨w, hw⟩ | ⟨w, hwk, hw⟩)
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr ⟨⟨w, hwk⟩, hw⟩

end Faces

variable {J : Type v} [LinearOrder J]

/-! ### The positive face is a product -/

/-- `glue` lands in the positive face `t_c = 1`. -/
lemma glue_mem_face {a c b : J} (h₁ : a < c) (h₂ : c < b) {U : SimplexCategoryᵒᵖ}
    (xy : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{v}).obj U) :
    (glue a c b).app U xy ∈ (face (⟨c, h₁, h₂⟩ : Int a b) 1).obj U := by
  change (if h : c < c then _ else if h' : c < c then _ else cst 1 U) = cst 1 U
  rw [dite_eq_right (lt_irrefl c), dite_eq_right (lt_irrefl c)]

/-! ### Negative faces are images of injective direct images -/

section Neg

variable {K : Type v} [LinearOrder K] (φ : J →o K) (hφ : Function.Injective φ)
  (a b : SimplicialThickening J) (h : a.as ≤ b.as) (w₀ : Int (φ a.as) (φ b.as))

/-- The coordinate `φ s` of the target cube. -/
def imCoord (s : Int a.as b.as) : Int (φ a.as) (φ b.as) :=
  ⟨φ s.1, φ.monotone.strictMono_of_injective hφ s.2.1, φ.monotone.strictMono_of_injective hφ s.2.2⟩

variable (hw₀ : ∀ s : J, φ s ≠ w₀.1) (hsurj : ∀ w' : Int (φ a.as) (φ b.as), w' ≠ w₀ → ∃ s : Int a.as b.as, φ s.1 = w'.1)

end Neg

end CubeNerve

end StableAdams.SectionedFibrationClassification
