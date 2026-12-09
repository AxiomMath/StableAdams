module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.AddCircle
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.TrivialCofibrations
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The polygonal circles `C_s`, the maps `d_s`, `a_s` and their degrees

`C_s = Cpoly s` (`s` consecutive edges, glued cyclically, pointed at the start of edge `0`) and
`d_s = dPoly s` are the objects of `StableAdams.SectionedFibrationClassification.SymSp`.

* `aPoly s : C_s ⟶ C` collapses every edge except edge `0`, which goes to the circle edge.
* The **orientation** of `C_s` is its fundamental edge loop `polyLoop s` in `|C_s|`: the concatenation
  of the realized edges `0, 1, …, s-1` (each edge run from its start vertex to its end vertex).
* The **degree** of a based map `f : C_s ⟶ C` is the winding number (`windNum`, lift to the universal
  cover `ℝ → ℝ/ℤ`) of the realized loop `angle ∘ |f| ∘ polyLoop s` in `|C| ≃ₜ ℝ/ℤ`
  (`angle`: the oriented realized circle).  It depends only on the homotopy class of `|f| ∘ polyLoop s`.
* `degree (dPoly s) = s`, `degree (aPoly s) = 1`, and `d_1` is an isomorphism.
-/

open CategoryTheory Limits Simplicial Topology unitInterval

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

/-! ### The collapse map `a_s` -/

/-- The edge components of `a_s`: edge `0` to the circle edge, all others to the basepoint. -/
noncomputable def aEdge {s : ℕ} (i : Fin s) : (Δ[1] : SSet.{0}) ⟶ SSet.S1 :=
  if i.val = 0 then SSet.S1.quotient
  else SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.S1.basepoint

lemma δ_aEdge {s : ℕ} (i : Fin s) (k : Fin 2) :
    SSet.stdSimplex.δ k ≫ aEdge i = SSet.S1.basepoint := by
  unfold aEdge
  split_ifs
  · exact SSet.S1.δ_quotient k
  · rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.δ k ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]

/-- The underlying map of `a_s`. -/
noncomputable def aPolyR (s : ℕ) : polySSet s ⟶ SSet.S1 :=
  coequalizer.desc (Sigma.desc fun i => aEdge i) (by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [polyU, polyV, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Category.assoc,
      Sigma.ι_desc, Sigma.ι_desc, δ_aEdge, δ_aEdge])

lemma ι_π_aPolyR (s : ℕ) (i : Fin s) :
    Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) i ≫ coequalizer.π (polyU s) (polyV s) ≫
      aPolyR s = aEdge i := by
  rw [aPolyR, coequalizer.π_desc, Sigma.ι_desc]

/-- `a_s : C_s ⟶ C`, collapsing all edges but edge `0`. -/
noncomputable def aPoly (s : ℕ) (hs : 0 < s) : Cpoly s hs ⟶ PointedSSet.circle :=
  Under.homMk (aPolyR s) (by
    have e : (SSet.stdSimplex.δ 1 ≫ Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) ⟨0, hs⟩ ≫
        coequalizer.π (polyU s) (polyV s)) ≫ aPolyR s = SSet.S1.basepoint := by
      rw [Category.assoc, Category.assoc, ι_π_aPolyR, δ_aEdge]
    exact e)

/-! ### Realized vertices and edges of `C_s` -/

/-- The point of `|Δ[0]|`. -/
noncomputable abbrev pt0 : |(Δ[0] : SSet.{0})| := stdSimplexHomeo 0 (default : stdSimplex ℝ (Fin 1))

lemma eq_pt0 (y : |(Δ[0] : SSet.{0})|) : y = pt0 := by
  rw [← (stdSimplexHomeo 0).apply_symm_apply y]
  exact congrArg _ (Subsingleton.elim _ _)

lemma intervalHomeo_zero' : intervalHomeo.{0} 0 = SSet.toTop.map (SSet.stdSimplex.δ 1) pt0 :=
  StableAdams.GammaSpaceHomotopyTheory.CircleRealization.intervalHomeo_eq_vertex 1 0 intervalHomeo_zero

lemma intervalHomeo_one' : intervalHomeo.{0} 1 = SSet.toTop.map (SSet.stdSimplex.δ 0) pt0 :=
  StableAdams.GammaSpaceHomotopyTheory.CircleRealization.intervalHomeo_eq_vertex 0 1 intervalHomeo_one

/-- The edge `i` of `C_s` as a map `Δ[1] ⟶ C_s`. -/
noncomputable abbrev εp {s : ℕ} (i : Fin s) : (Δ[1] : SSet.{0}) ⟶ polySSet s :=
  Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) i ≫ coequalizer.π (polyU s) (polyV s)

/-- The start vertex of edge `i`, realized. -/
noncomputable def vert {s : ℕ} (i : Fin s) : |polySSet s| :=
  SSet.toTop.map (SSet.stdSimplex.δ 1 ≫ εp i) pt0

lemma δ0_εp {s : ℕ} (i : Fin s) :
    SSet.stdSimplex.δ 0 ≫ εp i = SSet.stdSimplex.δ 1 ≫ εp (finRotate s i) := by
  have h := Sigma.ι (fun _ : Fin s => (Δ[0] : SSet.{0})) i ≫=
    coequalizer.condition (polyU s) (polyV s)
  rw [polyU, polyV, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Category.assoc] at h
  exact h

/-- The realized edge `i`, from its start vertex to the start vertex of edge `i + 1`. -/
noncomputable def edgePath {s : ℕ} (i : Fin s) : Path (vert i) (vert (finRotate s i)) where
  toFun t := SSet.toTop.map (εp i) (intervalHomeo.{0} t)
  continuous_toFun := (SSet.toTop.map _).hom.continuous.comp intervalHomeo.continuous
  source' := by
    rw [intervalHomeo_zero', vert, Functor.map_comp (f := SSet.stdSimplex.δ 1),
      ConcreteCategory.comp_apply]
  target' := by
    rw [intervalHomeo_one', vert, ← δ0_εp, Functor.map_comp (f := SSet.stdSimplex.δ 0),
      ConcreteCategory.comp_apply]

lemma edgePath_apply {s : ℕ} (i : Fin s) (t : I) :
    edgePath i t = SSet.toTop.map (εp i) (intervalHomeo.{0} t) := rfl

/-! ### The fundamental loop of `C_s` -/

/-! ### Degrees -/

/-- `angle ∘ |f|` for a map `f : polySSet s ⟶ S1`. -/
noncomputable def angMap {s : ℕ} (g : polySSet s ⟶ SSet.S1) : C(|polySSet s|, Circ) :=
  (angle : C(|(SSet.S1 : SSet.{0})|, Circ)).comp (SSet.toTop.map g).hom

lemma angle_basepoint_pt0 : angle (SSet.toTop.map SSet.S1.basepoint pt0) = 0 := by
  rw [SSet.S1.basepoint, Functor.map_comp, ConcreteCategory.comp_apply, ← intervalHomeo_one',
    angle_quotient]
  simp [AddCircle.coe_period]

lemma angle_const (y : |(Δ[1] : SSet.{0})|) :
    angle (SSet.toTop.map (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.S1.basepoint) y) = 0 := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply, eq_pt0 (SSet.toTop.map _ y)]
  exact angle_basepoint_pt0

lemma angMap_dPoly (s : ℕ) (i : Fin s) (t : I) :
    angMap (dPolyR s) (edgePath i t) = ((((1 : ℕ) : ℝ) * t : ℝ) : Circ) := by
  change angle (SSet.toTop.map (dPolyR s) (SSet.toTop.map (εp i) _)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
    show εp i ≫ dPolyR s = SSet.S1.quotient by rw [Category.assoc, ι_π_dPolyR], angle_quotient]
  simp

lemma angMap_aPoly (s : ℕ) (i : Fin s) (t : I) :
    angMap (aPolyR s) (edgePath i t) =
      ((((if i.val = 0 then 1 else 0 : ℕ) : ℝ) * t : ℝ) : Circ) := by
  change angle (SSet.toTop.map (aPolyR s) (SSet.toTop.map (εp i) _)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
    show εp i ≫ aPolyR s = aEdge i by rw [Category.assoc, ι_π_aPolyR]]
  unfold aEdge
  split_ifs
  · rw [angle_quotient]; simp
  · rw [angle_const]; simp

/-! ### `d_1` is the identity of the circle (an isomorphism) -/

/-- The inverse of `d_1`. -/
noncomputable def dPolyOneInv : SSet.S1 ⟶ polySSet 1 :=
  SSet.S1.desc (εp (0 : Fin 1)) (by
    rw [δ0_εp]; rfl)

theorem isIso_dPolyR_one : IsIso (dPolyR 1) := by
  refine ⟨⟨dPolyOneInv, ?_, ?_⟩⟩
  · apply coequalizer.hom_ext
    refine Sigma.hom_ext _ _ fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, Category.assoc (Sigma.ι _ _),
      ι_π_dPolyR, dPolyOneInv, SSet.S1.quotient_desc]
  · apply (cancel_epi SSet.S1.quotient).1
    rw [Category.comp_id, dPolyOneInv, SSet.S1.quotient_desc_assoc, Category.assoc, ι_π_dPolyR]

end StableAdams.SectionedFibrationClassification.SymStab
