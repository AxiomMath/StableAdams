module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.CubicalMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.AdjunctionModels
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularToCubical
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial versus cubical homotopy groups of the realization of a Kan complex

For a Kan complex `K` with vertex `x` and `n ≥ 1`, the composite

  `π_n^simp(K, x) --(η^o)_*--> π_n^simp(R_o L_o K, η x) --e--> π_n^□(L_o K, x) --(·)⁻¹--> π_n^□(L_o K, x)`

of the map induced by the unit `η^o : K ⟶ R_o L_o K` of the legacy adjunction
`StableAdams.GammaSpaceHomotopyTheory.Models.CoordinateSimplex.sSetTopAdj`, the singular-to-cubical anti-isomorphism
`CubeComparison.cubeMap` (`e(ab) = e(b)e(a)`), and inversion, is a group isomorphism
`kanCubicalMulEquiv K x n`. It is natural in
based simplicial maps (`kanCubicalMulEquiv_naturality`). Transport along the realization
isomorphism `θ : L_o ≅ L_b` (`StableAdams.GammaSpaceHomotopyTheory.Models.theta`) gives the
comparison for the baseline realization (`kanCubicalMulEquivBaseline`), also natural
(`kanCubicalMulEquivBaseline_naturality`); by the unit equation `theta_unit`, `θ` carries the
legacy unit to the baseline unit (`unitO_theta`).

The base point of `L_o K` is `basePt K x`, the point corresponding to the vertex `η^o x` of
`R_o L_o K` (`TopCat.toSSetObj₀Equiv`).
-/

open CategoryTheory Simplicial
open scoped Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

namespace KanCubical

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.GammaSpaceHomotopyTheory.SingularCube StableAdams.GammaSpaceHomotopyTheory.Models CubeComparison
  CubicalMap

/-! ### The composite for an arbitrary map to a singular complex -/

section Generic

variable {K : SSet.{u}} [KanComplex K] {x : K _⦋0⦌} {T : TopCat.{u}} {t : T}

/-- Postcomposition with `u : K ⟶ Sing T`, then the singular-to-cubical comparison, then
inversion. -/
noncomputable def compMap (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) (n : ℕ)
    (a : π K (n + 1) x) : HomotopyGroup (Fin (n + 1)) T t :=
  (cubeMap t (n + 1) (mapπ u hu a))⁻¹

lemma compMap_mk (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) (n : ℕ)
    (p : K.PtSimplex (n + 1) x) :
    compMap u hu n (π.mk p) =
      Inv.inv (α := HomotopyGroup (Fin (n + 1)) T t) (Quotient.mk _ (cubeLoop (push u hu p))) :=
  rfl

lemma compMap_mul (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) (n : ℕ)
    (a b : π K (n + 1) x) : compMap u hu n (a * b) = compMap u hu n a * compMap u hu n b := by
  unfold compMap
  rw [show mapπ u hu (a * b) = mapπ u hu a * mapπ u hu b from mapπ_mulAt u hu _ a b,
    cubeMap_mul, mul_inv_rev]

lemma compMap_bijective (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) (n : ℕ)
    (hb : Function.Bijective (mapπ (n := n + 1) u hu)) :
    Function.Bijective (compMap u hu n) :=
  inv_involutive.bijective.comp (cubeMap_bijective.comp hb)

/-- The composite as a group isomorphism, when postcomposition with `u` is bijective. -/
noncomputable def compMulEquiv (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) (n : ℕ)
    (hb : Function.Bijective (mapπ (n := n + 1) u hu)) :
    π K (n + 1) x ≃* HomotopyGroup (Fin (n + 1)) T t :=
  MulEquiv.mk' (Equiv.ofBijective _ (compMap_bijective u hu n hb)) (compMap_mul u hu n)

@[simp] lemma compMulEquiv_apply (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) (n : ℕ)
    (hb : Function.Bijective (mapπ (n := n + 1) u hu)) (a : π K (n + 1) x) :
    compMulEquiv u hu n hb a = compMap u hu n a := rfl

lemma compMap_congr {u u' : K ⟶ TopCat.toSSet.obj T} (h : u = u') (hu : u.app _ x = y0 t)
    (n : ℕ) (a : π K (n + 1) x) : compMap u hu n a = compMap u' (h ▸ hu) n a := by
  subst h; rfl

lemma compMap_precomp {K' : SSet.{u}} [KanComplex K'] {x' : K' _⦋0⦌} (f : K' ⟶ K)
    (hf : f.app _ x' = x) (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) (n : ℕ)
    (a : π K' (n + 1) x') :
    compMap u hu n (mapπ f hf a) =
      compMap (f ≫ u) (by rw [comp_app, ConcreteCategory.comp_apply, hf, hu]) n a := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  rfl

omit [KanComplex K] in
lemma postcomp_app_eq {T' : TopCat.{u}} (g : T ⟶ T') {t' : T'} (hg : g t = t')
    (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) :
    (u ≫ TopCat.toSSet.map g).app _ x = y0 t' := by
  rw [comp_app, ConcreteCategory.comp_apply, hu]
  exact (y0_map g).trans (congrArg y0 hg)

lemma compMap_postcomp {T' : TopCat.{u}} (g : T ⟶ T') {t' : T'} (hg : g t = t')
    (u : K ⟶ TopCat.toSSet.obj T) (hu : u.app _ x = y0 t) (n : ℕ) (a : π K (n + 1) x) :
    cubicalMap g.hom hg (compMap u hu n a) =
      compMap (u ≫ TopCat.toSSet.map g) (postcomp_app_eq g hg u hu) n a := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  rw [compMap_mk, compMap_mk]
  exact cubicalMap_inv g.hom hg _

/-- **Naturality of the composite**: if `u ≫ Sing g = f ≫ u'`, the composites for `u` and `u'`
are intertwined by `f_*` and `g_*`. -/
lemma compMap_natural {K' : SSet.{u}} [KanComplex K'] {x' : K' _⦋0⦌} (f : K ⟶ K')
    (hf : f.app _ x = x') {T' : TopCat.{u}} {t' : T'} (u : K ⟶ TopCat.toSSet.obj T)
    (hu : u.app _ x = y0 t) (u' : K' ⟶ TopCat.toSSet.obj T') (hu' : u'.app _ x' = y0 t')
    (g : T ⟶ T') (hg : g t = t') (E : u ≫ TopCat.toSSet.map g = f ≫ u') (n : ℕ)
    (a : π K (n + 1) x) :
    compMap u' hu' n (mapπ f hf a) = cubicalMap g.hom hg (compMap u hu n a) := by
  rw [compMap_precomp, compMap_postcomp, compMap_congr E]

lemma mapπ_bijective_congr {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    {x : X _⦋0⦌} {y y' : Y _⦋0⦌} {n : ℕ} (h : f.app _ x = y) (e : y = y')
    (hb : Function.Bijective (mapπ (n := n) f h)) :
    Function.Bijective (mapπ (n := n) f (h.trans e)) := by
  subst e; exact hb

end Generic

/-! ### The legacy realization -/

variable (K : SSet.{u}) [KanComplex K] (x : K _⦋0⦌)

/-- The unit `η^o_K : K ⟶ R_o L_o K` of the legacy adjunction. -/
noncomputable abbrev unitO : K ⟶ TopCat.toSSet.obj (CoordinateSimplex.realization.obj K) :=
  CoordinateSimplex.sSetTopAdj.unit.app K ≫ alphaOB.hom.app (CoordinateSimplex.realization.obj K)

/-- The base point of `L_o K` determined by the vertex `x`: the point of `L_o K` corresponding to
the vertex `η^o x` of `R_o L_o K`. -/
noncomputable def basePt : CoordinateSimplex.realization.obj K :=
  TopCat.toSSetObj₀Equiv ((unitO K).app _ x)

omit [KanComplex K] in
lemma unitO_app_eq : (unitO K).app _ x = y0 (basePt K x) :=
  (Equiv.symm_apply_apply _ _).symm

/-- Milnor's theorem for the legacy unit (`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.bijective_mapπ_unit`). -/
lemma unitO_bijective (n : ℕ) :
    Function.Bijective (mapπ (n := n) (unitO K) (unitO_app_eq K x)) := by
  have hθ : unitO K ≫ TopCat.toSSet.map (theta.hom.app K) = sSetTopAdj.unit.app K :=
    (Category.assoc _ _ _).trans (theta_unit K)
  have hc : (unitO K ≫ TopCat.toSSet.map (theta.hom.app K)).app _ x =
      (TopCat.toSSet.map (theta.hom.app K)).app _ (y0 (basePt K x)) := by
    rw [comp_app, ConcreteCategory.comp_apply, unitO_app_eq]
  have key : ∀ (u : K ⟶ TopCat.toSSet.obj (SSet.toTop.obj K)), u = sSetTopAdj.unit.app K →
      ∀ {y} (hy : u.app _ x = y), Function.Bijective (mapπ (n := n) u hy) := by
    rintro u rfl y rfl
    exact KanQuillen.Milnor.bijective_mapπ_unit n K x
  have hi := KanQuillen.Milnor.bijective_mapπ_of_iso (n := n) (TopCat.toSSet.mapIso (theta.app K))
    (rfl : _ = (TopCat.toSSet.map (theta.hom.app K)).app _ (y0 (basePt K x)))
  refine (Function.Bijective.of_comp_iff' hi _).1 ?_
  rw [show mapπ (n := n) (TopCat.toSSet.mapIso (theta.app K)).hom
        (rfl : _ = (TopCat.toSSet.map (theta.hom.app K)).app _ (y0 (basePt K x))) ∘
      mapπ (n := n) (unitO K) (unitO_app_eq K x) =
      mapπ (n := n) (unitO K ≫ TopCat.toSSet.map (theta.hom.app K)) hc from
    funext fun a => KanQuillen.Milnor.mapπ_comp_apply _ _ _ _ hc a]
  exact key _ hθ hc

/-- **The comparison** `π_{n+1}^simp(K, x) ≃* π_{n+1}^□(L_o K, x)`: the unit, then the
singular-to-cubical anti-isomorphism, then inversion. -/
noncomputable def kanCubicalMulEquiv (n : ℕ) :
    π K (n + 1) x ≃* HomotopyGroup (Fin (n + 1)) (CoordinateSimplex.realization.obj K) (basePt K x) :=
  compMulEquiv (unitO K) (unitO_app_eq K x) n (unitO_bijective K x (n + 1))

/-- The forward map of the comparison, as the composite of the named steps. -/
theorem kanCubicalMulEquiv_apply (n : ℕ) (a : π K (n + 1) x) :
    kanCubicalMulEquiv K x n a =
      (cubeMap (basePt K x) (n + 1) (mapπ (unitO K) (unitO_app_eq K x) a))⁻¹ := rfl

/-- The forward map on a representative `p : Δ[n+1] ⟶ K`: the inverse of the class of the cube
`sim (p ≫ η^o) ∘ sb`. -/
theorem kanCubicalMulEquiv_mk (n : ℕ) (p : K.PtSimplex (n + 1) x) :
    kanCubicalMulEquiv K x n (π.mk p) =
      Inv.inv (α := HomotopyGroup (Fin (n + 1)) (CoordinateSimplex.realization.obj K) (basePt K x))
        (Quotient.mk _ (cubeLoop (push (unitO K) (unitO_app_eq K x) p))) := rfl

variable {K x}

omit [KanComplex K] in
lemma unitO_naturality {K' : SSet.{u}} (f : K ⟶ K') :
    unitO K ≫ TopCat.toSSet.map (CoordinateSimplex.realization.map f) = f ≫ unitO K' := by
  rw [Category.assoc, ← alphaOB.hom.naturality, ← Category.assoc,
    CoordinateSimplex.sSetTopAdj.unit_naturality, Category.assoc]

omit [KanComplex K] in
/-- The base points are natural. -/
lemma basePt_naturality {K' : SSet.{u}} [KanComplex K'] (f : K ⟶ K') {x' : K' _⦋0⦌}
    (hf : f.app _ x = x') : CoordinateSimplex.realization.map f (basePt K x) = basePt K' x' := by
  apply TopCat.toSSetObj₀Equiv.symm.injective
  change y0 (CoordinateSimplex.realization.map f (basePt K x)) = y0 (basePt K' x')
  rw [← y0_map, ← unitO_app_eq, ← unitO_app_eq, ← hf]
  exact congrArg (fun φ : K ⟶ _ => φ.app _ x) (unitO_naturality f)

/-- **Naturality in based simplicial maps** between Kan complexes. -/
theorem kanCubicalMulEquiv_naturality {K' : SSet.{u}} [KanComplex K'] (f : K ⟶ K')
    {x' : K' _⦋0⦌} (hf : f.app _ x = x') (n : ℕ) (a : π K (n + 1) x) :
    kanCubicalMulEquiv K' x' n (mapπHom f hf a) =
      cubicalMap (CoordinateSimplex.realization.map f).hom (basePt_naturality f hf)
        (kanCubicalMulEquiv K x n a) :=
  compMap_natural f hf _ _ _ _ _ _ (unitO_naturality f) n a

/-! ### Transport to the baseline and weight realizations -/

variable (K x)

/-- The comparison for the baseline realization `L_b = SSet.toTop`, transported along `θ_K`. -/
noncomputable def kanCubicalMulEquivBaseline (n : ℕ) :
    π K (n + 1) x ≃* HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj K)
      (theta.hom.app K (basePt K x)) :=
  (kanCubicalMulEquiv K x n).trans (cubicalMulEquiv (theta.app K) (basePt K x))

omit [KanComplex K] in
/-- `R_b(θ_K) ∘ η^o_K = η^b_K` (the paired-adjunction equation `theta_unit`, with `α_{o→b}` the
identity). -/
lemma unitO_theta : unitO K ≫ TopCat.toSSet.map (theta.hom.app K) = sSetTopAdj.unit.app K := by
  rw [← theta_unit K, Category.assoc]

omit [KanComplex K] in
lemma unitB_app_eq : (sSetTopAdj.unit.app K).app _ x = y0 (theta.hom.app K (basePt K x)) := by
  rw [← unitO_theta K, comp_app, ConcreteCategory.comp_apply, unitO_app_eq]
  exact y0_map _

variable {K x}

/-- Naturality of the baseline comparison. -/
theorem kanCubicalMulEquivBaseline_naturality {K' : SSet.{u}} [KanComplex K'] (f : K ⟶ K')
    {x' : K' _⦋0⦌} (hf : f.app _ x = x') (n : ℕ) (a : π K (n + 1) x) :
    kanCubicalMulEquivBaseline K' x' n (mapπHom f hf a) =
      cubicalMap (SSet.toTop.map f).hom
        (by rw [← basePt_naturality f hf]; exact
          (ConcreteCategory.congr_hom (theta.hom.naturality f) (basePt K x)).symm)
        (kanCubicalMulEquivBaseline K x n a) := by
  change cubicalMap (theta.hom.app K').hom rfl (kanCubicalMulEquiv K' x' n (mapπHom f hf a)) = _
  rw [kanCubicalMulEquiv_naturality, cubicalMap_comp]
  change _ = cubicalMap (SSet.toTop.map f).hom _
    (cubicalMap (theta.hom.app K).hom rfl (kanCubicalMulEquiv K x n a))
  have h : (theta.hom.app K').hom.comp (CoordinateSimplex.realization.map f).hom =
      (SSet.toTop.map f).hom.comp (theta.hom.app K).hom := by
    rw [← TopCat.hom_comp, ← TopCat.hom_comp, theta.hom.naturality]
  rw [cubicalMap_comp, cubicalMap_congr h]

end KanCubical

end StableAdams.ArithmeticFractureSquare.SimplicialModel
