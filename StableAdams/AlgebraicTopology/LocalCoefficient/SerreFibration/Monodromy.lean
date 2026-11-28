module

public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.PathSimplex
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
public import TauCeti.AlgebraicTopology.LocalCoefficient
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.NormalizedChains.RelativePair
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Path monodromy of a Serre fibration on fibre homology

Let `p : E ⟶ B` be a map whose
singular map `Sing p` is a Kan fibration (e.g. a Serre fibration, `isKanFibration_toSSet_map`).
For a path `γ` from `x` to `y` in `B`, write `P_γ = Δ[1] ×_{Sing B} Sing E` for the singular
pullback of `Sing p` over the singular edge `γ̂ = pathSimplex γ`. The two fibre inclusions

  `Sing (p⁻¹ x) ≅ (Sing p)⁻¹(γ̂ 0) ⟶ P_γ ⟵ (Sing p)⁻¹(γ̂ 1) ≅ Sing (p⁻¹ y)`

induce isomorphisms on normalized homology (the simplex argument,
`isIso_nH_fibreToCellAt`), and the **path monodromy**
`monodromy R n p γ : H_n(Sing p⁻¹ x) ≅ H_n(Sing p⁻¹ y)` is the resulting span transport
(`monodromy'_hom_comp_span`). By construction it is the edge transport `edgeTransport'` of the
Kan fibration `Sing p` along `γ̂` read through the fibre identification `fibreIso`
(`monodromy_hom_eq_edgeTransport`).

It depends only on the homotopy class of `γ` rel endpoints (`monodromy_eq_of_homotopy`, via the
two affine triangles of a homotopy), sends constant paths to the identity, and is multiplicative
(`monodromy_trans`, via the singular triangle `(x₀, x₁, x₂) ↦ (γ₁ * γ₂)(x₁/2 + x₂)`). Hence it is
a Tau Ceti local coefficient system on the fundamental groupoid (`monodromySystem`).

Here "the singular pullback over the path" is the simplicial pullback `P_γ` along the singular
edge; the comparison with the singular complex of the topological pullback `I ×_B E` is not part
of this file.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSingularTransport

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Normalized homology of an isomorphism. -/
def nHIso {Z W : SSet.{u}} (e : Z ≅ W) : NH R n Z ≅ NH R n W where
  hom := nH R n e.hom
  inv := nH R n e.inv
  hom_inv_id := by rw [← nH_comp, e.hom_inv_id, nH_id]
  inv_hom_id := by rw [← nH_comp, e.inv_hom_id, nH_id]

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-- The vertex of `Sing B` at a point. -/
abbrev vtx (x : B) : (TopCat.toSSet.obj B) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x

/-- `H_n(Sing p⁻¹ x) ≅ H_n((Sing p)⁻¹ x)`, from the fibre identification. -/
def fibreNH (x : B) :
    NH R n (TopCat.toSSet.obj (fiberTop p x)) ≅ NH R n (fibre (TopCat.toSSet.map p) (vtx x) : SSet.{u}) :=
  nHIso R n (fibreIso (vtx x) x (Equiv.apply_symm_apply _ _))

lemma δ_one_pathSimplex_eq {γ : C(I, B)} {x : B} (hx : γ 0 = x) :
    (TopCat.toSSet.obj B).δ 1 (pathSimplex γ) = vtx x := by
  rw [δ_one_pathSimplex, hx]

lemma δ_zero_pathSimplex_eq {γ : C(I, B)} {y : B} (hy : γ 1 = y) :
    (TopCat.toSSet.obj B).δ 0 (pathSimplex γ) = vtx y := by
  rw [δ_zero_pathSimplex, hy]

variable [Fibration (TopCat.toSSet.map p)]

/-- The transport along a singular edge only depends on the edge. -/
lemma edgeTransport'_congr_edge {X Y : SSet.{u}} (q : X ⟶ Y) [Fibration q] {e e' : Y _⦋1⦌}
    (he : e = e') (y₀ y₁ : Y _⦋0⦌) (h₀ : Y.δ 1 e = y₀) (h₁ : Y.δ 0 e = y₁) (h₀' : Y.δ 1 e' = y₀)
    (h₁' : Y.δ 0 e' = y₁) :
    edgeTransport' R n q e y₀ y₁ h₀ h₁ = edgeTransport' R n q e' y₀ y₁ h₀' h₁' := by
  subst he; rfl

/-- **Path monodromy** along a map `γ : I → B` with `γ 0 = x` and `γ 1 = y`. -/
def monodromy' (γ : C(I, B)) {x y : B} (hx : γ 0 = x) (hy : γ 1 = y) :
    NH R n (TopCat.toSSet.obj (fiberTop p x)) ≅ NH R n (TopCat.toSSet.obj (fiberTop p y)) :=
  fibreNH R n p x ≪≫
    edgeTransport' R n (TopCat.toSSet.map p) (pathSimplex γ) (vtx x) (vtx y)
      (δ_one_pathSimplex_eq hx) (δ_zero_pathSimplex_eq hy) ≪≫ (fibreNH R n p y).symm

/-- **(B3) Path monodromy** along a path `γ` from `x` to `y`. -/
def monodromy {x y : B} (γ : Path x y) :
    NH R n (TopCat.toSSet.obj (fiberTop p x)) ≅ NH R n (TopCat.toSSet.obj (fiberTop p y)) :=
  monodromy' R n p γ.toContinuousMap γ.source γ.target

/-- **(B3) Identification with the edge transport** of the Kan fibration `Sing p` along the
singular edge of `γ`, under the fibre identification `Sing (p⁻¹ x) ≅ (Sing p)⁻¹ x`. -/
lemma monodromy'_hom_eq_edgeTransport (γ : C(I, B)) {x y : B} (hx : γ 0 = x) (hy : γ 1 = y) :
    (monodromy' R n p γ hx hy).hom ≫ (fibreNH R n p y).hom =
      (fibreNH R n p x).hom ≫ (edgeTransport' R n (TopCat.toSSet.map p) (pathSimplex γ) (vtx x)
        (vtx y) (δ_one_pathSimplex_eq hx) (δ_zero_pathSimplex_eq hy)).hom := by
  simp [monodromy']

lemma monodromy_hom_eq_edgeTransport {x y : B} (γ : Path x y) :
    (monodromy R n p γ).hom ≫ (fibreNH R n p y).hom =
      (fibreNH R n p x).hom ≫ (edgeTransport' R n (TopCat.toSSet.map p)
        (pathSimplex γ.toContinuousMap) (vtx x) (vtx y) (δ_one_pathSimplex_eq γ.source)
        (δ_zero_pathSimplex_eq γ.target)).hom :=
  monodromy'_hom_eq_edgeTransport R n p _ _ _

/-- The inclusion `Sing (p⁻¹ x) ⟶ P_γ` of the fibre at the vertex `j` of the singular pullback
over the edge of `γ`. -/
def spanLeg (γ : C(I, B)) (j : Fin 2) {x : B}
    (hx : (charMap (pathSimplex γ)).app _ (vtxAt j) = vtx x) :
    TopCat.toSSet.obj (fiberTop p x) ⟶ Cell (TopCat.toSSet.map p) (pathSimplex γ) :=
  (fibreIso (vtx x) x (Equiv.apply_symm_apply _ _)).hom ≫
    fibreToCellAt (TopCat.toSSet.map p) (pathSimplex γ) (vtxAt j) (vtx x) hx

lemma charMap_vtxAt_zero_eq {γ : C(I, B)} {x : B} (hx : γ 0 = x) :
    (charMap (pathSimplex γ)).app _ (vtxAt 0) = vtx x :=
  (charMap_app_vtxAt_one _).trans (δ_one_pathSimplex_eq hx)

lemma charMap_vtxAt_one_eq {γ : C(I, B)} {y : B} (hy : γ 1 = y) :
    (charMap (pathSimplex γ)).app _ (vtxAt 1) = vtx y :=
  (charMap_app_vtxAt_zero _).trans (δ_zero_pathSimplex_eq hy)

instance isIso_nH_spanLeg (γ : C(I, B)) (j : Fin 2) {x : B}
    (hx : (charMap (pathSimplex γ)).app _ (vtxAt j) = vtx x) :
    IsIso (nH R n (spanLeg p γ j hx)) := by
  rw [spanLeg, nH_comp]
  infer_instance

/-- **(B3) The span description**: the monodromy is the unique map `φ` with
`φ ≫ (ι₁)_* = (ι₀)_*` for the two fibre inclusions `ι₀, ι₁` into the singular pullback over the
path; both legs are homology isomorphisms (`isIso_nH_spanLeg`). -/
lemma monodromy'_hom_comp_span (γ : C(I, B)) {x y : B} (hx : γ 0 = x) (hy : γ 1 = y) :
    (monodromy' R n p γ hx hy).hom ≫ nH R n (spanLeg p γ 1 (charMap_vtxAt_one_eq hy)) =
      nH R n (spanLeg p γ 0 (charMap_vtxAt_zero_eq hx)) := by
  have e : nH R n (fibreIso (p := p) (vtx y) y (Equiv.apply_symm_apply _ _)).inv ≫
      nH R n (fibreIso (p := p) (vtx y) y (Equiv.apply_symm_apply _ _)).hom = 𝟙 _ := by
    rw [← nH_comp, Iso.inv_hom_id, nH_id]
  simp only [monodromy', fibreNH, nHIso, edgeTransport', simplexTransport, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, asIso_inv, spanLeg, nH_comp, Category.assoc, reassoc_of% e,
    IsIso.inv_hom_id, Category.comp_id]

/-! ### Constant paths, composition and homotopy invariance -/

lemma monodromy'_const (x : B) :
    monodromy' R n p (ContinuousMap.const I x) (x := x) (y := x) rfl rfl = Iso.refl _ := by
  have := edgeTransport'_degenerate R n (TopCat.toSSet.map p) (vtx x) (vtx x) (vtx x)
    (by rw [← pathSimplex_const]; exact δ_one_pathSimplex_eq rfl)
    (by rw [← pathSimplex_const]; exact δ_zero_pathSimplex_eq rfl)
  have h := (edgeTransport'_congr_edge R n _ (pathSimplex_const x) (vtx x) (vtx x)
    (δ_one_pathSimplex_eq rfl) (δ_zero_pathSimplex_eq rfl) _ _).trans this
  dsimp only [monodromy']
  rw [h]
  ext1
  simp

/-- The transports along the three edges of a singular triangle compose. -/
lemma monodromy'_triangle (τ : (TopCat.toSSet.obj B) _⦋2⦌) {γ₀₁ γ₁₂ γ₀₂ : C(I, B)}
    (h₂ : (TopCat.toSSet.obj B).δ 2 τ = pathSimplex γ₀₁)
    (h₀ : (TopCat.toSSet.obj B).δ 0 τ = pathSimplex γ₁₂)
    (h₁ : (TopCat.toSSet.obj B).δ 1 τ = pathSimplex γ₀₂) {x y z : B}
    (hx : γ₀₁ 0 = x) (hy : γ₀₁ 1 = y) (hy' : γ₁₂ 0 = y) (hz : γ₁₂ 1 = z) (hx' : γ₀₂ 0 = x)
    (hz' : γ₀₂ 1 = z) :
    monodromy' R n p γ₀₁ hx hy ≪≫ monodromy' R n p γ₁₂ hy' hz = monodromy' R n p γ₀₂ hx' hz' := by
  have key := edgeTransport_comp R n (TopCat.toSSet.map p) τ (vtx x) (vtx y) (vtx z)
    (by rw [h₂]; exact δ_one_pathSimplex_eq hx) (by rw [h₂]; exact δ_zero_pathSimplex_eq hy)
    (by rw [h₀]; exact δ_one_pathSimplex_eq hy') (by rw [h₀]; exact δ_zero_pathSimplex_eq hz)
    (by rw [h₁]; exact δ_one_pathSimplex_eq hx') (by rw [h₁]; exact δ_zero_pathSimplex_eq hz')
  rw [edgeTransport'_congr_edge R n _ h₂ _ _ _ _ (δ_one_pathSimplex_eq hx) (δ_zero_pathSimplex_eq hy),
    edgeTransport'_congr_edge R n _ h₀ _ _ _ _ (δ_one_pathSimplex_eq hy') (δ_zero_pathSimplex_eq hz),
    edgeTransport'_congr_edge R n _ h₁ _ _ _ _ (δ_one_pathSimplex_eq hx')
      (δ_zero_pathSimplex_eq hz')] at key
  rw [monodromy', monodromy', monodromy', ← key]
  ext1
  simp

/-- **(B3) Composition**: monodromy along `γ₁ * γ₂` is monodromy along `γ₁` then `γ₂`. -/
lemma monodromy_trans {x y z : B} (γ₁ : Path x y) (γ₂ : Path y z) :
    monodromy R n p (γ₁.trans γ₂) = monodromy R n p γ₁ ≪≫ monodromy R n p γ₂ :=
  (monodromy'_triangle R n p (compTriangle γ₁ γ₂) (δ_two_compTriangle γ₁ γ₂)
    (δ_zero_compTriangle γ₁ γ₂) (δ_one_compTriangle γ₁ γ₂) _ _ _ _ _ _).symm

lemma monodromy_refl (x : B) : monodromy R n p (Path.refl x) = Iso.refl _ :=
  monodromy'_const R n p x

/-- **(B3) Homotopy invariance**: monodromy depends only on the class of `γ` rel endpoints. -/
lemma monodromy_eq_of_homotopy {x y : B} {γ γ' : Path x y} (F : Path.Homotopy γ γ') :
    monodromy R n p γ = monodromy R n p γ' := by
  have h0 : diagonal F 0 = x := Path.Homotopy.source F 0
  have h1 : diagonal F 1 = y := Path.Homotopy.target F 1
  have t₁ := monodromy'_triangle R n p (homotopyTriangle₁ F) (δ_two_homotopyTriangle₁ F)
    (δ_zero_homotopyTriangle₁ F) (δ_one_homotopyTriangle₁ F) (x := x) (y := y) (z := y) γ.source γ.target rfl rfl h0 h1
  have t₂ := monodromy'_triangle R n p (homotopyTriangle₂ F) (δ_two_homotopyTriangle₂ F)
    (δ_zero_homotopyTriangle₂ F) (δ_one_homotopyTriangle₂ F) (x := x) (y := x) (z := y) rfl rfl γ'.source γ'.target h0 h1
  simp only [monodromy'_const, Iso.trans_refl] at t₁
  simp only [monodromy'_const, Iso.refl_trans] at t₂
  exact t₁.trans t₂.symm

/-! ### The local coefficient system -/

/-- **(B3) The path-monodromy local system** of `p` on the fundamental groupoid of `B`, with
fibre `H_n(Sing p⁻¹ x)` at `x`. -/
def monodromySystem : TauCeti.LocalCoefficientSystem.{u, u, u} R B where
  obj x := NH R n (TopCat.toSSet.obj (fiberTop p x.as))
  map {x y} c := Quotient.lift (s := Path.Homotopic.setoid x.as y.as)
    (fun γ => (monodromy R n p γ).hom) (fun _ _ ⟨F⟩ => by rw [monodromy_eq_of_homotopy R n p F]) c
  map_id x := by
    change (monodromy R n p (Path.refl x.as)).hom = _
    rw [monodromy_refl]
    rfl
  map_comp {x y z} f g := by
    induction f using Quotient.ind
    induction g using Quotient.ind
    rename_i γ₁ γ₂
    change (monodromy R n p (γ₁.trans γ₂)).hom = _
    rw [monodromy_trans]
    rfl

lemma monodromySystem_map_mk {x y : B} (γ : Path x y) :
    (monodromySystem R n p).map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y)
      (Path.Homotopic.Quotient.mk γ) = (monodromy R n p γ).hom :=
  rfl

end StableAdams.ArithmeticFractureSquare.SerreSingularTransport
