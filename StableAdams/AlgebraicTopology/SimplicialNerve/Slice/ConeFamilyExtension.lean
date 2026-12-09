module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeComplex
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubeFaces
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Extending cubical cone families along anodyne extensions

For a locally Kan `C`, a subcomplex `S ⊆ X` with `S ↪ X` anodyne and a cone family `hf` over `S`, there
is a cone family over `X` restricting to `hf`. Faces are adjoined in increasing size: for a face
`σ = B ∪ {t}` with `|B| = k`, every face of the cube `I^B` carries a value prescribed by the faces of
size `< k` (deletion at `0`, composition with the fixed suffix interval at `1`); these agree on all
intersections (two zero faces by deletion, a zero and a one face by deletion in the prefix family or in
the suffix interval, two one faces by enriched associativity and the composition law of `d`), so
together with `hf` they define a map on `(X × ∂I^B) ∪ (S × I^B)`, and this pushout-product of an
anodyne extension with the cube boundary inclusion is anodyne, so the map extends into the Kan
`C(A, d_t)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O}

/-! ### Generic helpers -/

/-- Values of a family at equal faces agree on corresponding points. -/
lemma fam_congr {A : O} {Y : SSet.{v}} (g : Fam K d A Y) (t : Fin (m + 1)) {B B' : Finset (Fin (m + 1))}
    (hB : B = B') (h : Adm K t B) (h' : Adm K t B') {U : SimplexCategoryᵒᵖ} (y : Y.obj U)
    (c : (Cb.{v} B).obj U) (c' : (Cb.{v} B').obj U) (hc : ∀ k (hk : k ∈ B) (hk' : k ∈ B'), cv c (crd k hk) = cv c' (crd k hk')) :
    (g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (g t B' h').app U ((y, c') : (Y ⊗ Cb.{v} B' : SSet.{v}).obj U) := by
  subst hB
  congr 3
  funext k
  exact hc k.1.down k.2 k.2

/-- The equations of a family at one face `B ∪ {t}`. -/
def EqAt {A : O} {Y : SSet.{v}} (g : Fam K d A Y) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (h : Adm K t B) :
    Prop :=
  (∀ (w : Fin (m + 1)) (hw : w ∈ B) (U : SimplexCategoryᵒᵖ) (y : Y.obj U) (c : (Cb.{v} B).obj U),
      cv c (crd w hw) = cst 0 U →
      (g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
        (g t (B.erase w) (h.erase w)).app U
          ((y, (resC (Finset.erase_subset w B)).app U c) : (Y ⊗ Cb.{v} (B.erase w) : SSet.{v}).obj U)) ∧
  (∀ (w : Fin (m + 1)) (hw : w ∈ B) (U : SimplexCategoryᵒᵖ) (y : Y.obj U) (c : (Cb.{v} B).obj U),
      cv c (crd w hw) = cst 1 U →
      (g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
        (eComp SSet.{v} A (ob K d w (h.pre hw).vert) (ob K d t h.vert)).app U
          ((g w _ (h.pre hw)).app U
            ((y, (resC (Finset.filter_subset _ B)).app U c) : (Y ⊗ Cb.{v} (B.filter (· < w)) : SSet.{v}).obj U),
           (Iv K d w t _ (h.suf hw)).app U ((resC (Finset.filter_subset _ B)).app U c)))

/-! ### The prescribed boundary values -/

section Pieces

variable {A : O} {X : SSet.{v}} (g : Fam K d A X)

/-- **The value prescribed on the face `t_w = ε`** of `I^B` by the smaller faces. -/
noncomputable def pv (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (h : Adm K t B) (w : Fin (m + 1)) (hw : w ∈ B)
    (ε : Fin 2) {U : SimplexCategoryᵒᵖ} (x : X.obj U) (c : (Cb.{v} B).obj U) :
    (EnrichedCategory.Hom (V := SSet.{v}) A (ob K d t h.vert)).obj U :=
  if ε = 0 then (g t (B.erase w) (h.erase w)).app U
      ((x, (resC (Finset.erase_subset w B)).app U c) : (X ⊗ Cb.{v} (B.erase w) : SSet.{v}).obj U)
  else (eComp SSet.{v} A (ob K d w (h.pre hw).vert) (ob K d t h.vert)).app U
          ((g w _ (h.pre hw)).app U
            ((x, (resC (Finset.filter_subset _ B)).app U c) : (X ⊗ Cb.{v} (B.filter (· < w)) : SSet.{v}).obj U),
           (Iv K d w t _ (h.suf hw)).app U ((resC (Finset.filter_subset _ B)).app U c))

end Pieces


/-! ### Agreement of the prescribed values on intersections -/

/-! ### Extending along anodyne maps -/

/-! ### The boundary map of a face -/

section Step

variable {A : O} {X : SSet.{v}} (S : X.Subcomplex) (hf : Fam K d A (S : SSet.{v})) (hhf : IsCone hf)
  (g : Fam K d A X) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (h : Adm K t B)

/-- The pushout-product `(X × ∂I^B) ∪ (S × I^B)`. -/
abbrev UP : (X ⊗ Cb.{v} B).Subcomplex := S.unionProd (bd (Crd.{v} B))

variable (hres : g.pull S.ι = hf) (hlow : ∀ t' B' h', B'.card < B.card → EqAt g t' B' h')

end Step

/-! ### Adjoining the faces of one size -/

end SufCone

end StableAdams.SectionedFibrationClassification
