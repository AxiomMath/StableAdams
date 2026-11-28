module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Sheaves.Stalks
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.RetractVanishing
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.GermVanishingOverOpen
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic higher direct image presheaves, and their stalks for the curve family

This file defines, for a continuous
`σ : X → Y` and a field `k`, the presheaf of `k`-modules on `Y`

  `W ↦ H^n(σ⁻¹ W; k)`, with restriction the actual `ConstCoh` pullback along the inclusions,

whose sheafification is `R^n σ_* k` (Mathlib `TopCat.Presheaf`, stalks as filtered colimits). For the curve family
`σ = (x(G x₁), …, x(G x_m)) : AffPt A → ℂ^m` of a finite projection in Noether position, all stalks of this presheaf in
degrees `≥ 2` vanish at every point of the base (`curveFam_germ_zero_open`): `R^{≥2} σ_* = 0`, stated with
Mathlib's stalk.

* `dirIncl`, **`dirImPre`**: the presheaf;
* `curveSigma`: the curve-family projection as a map of spaces;
* **`curveFam_stalk_zero`**.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {Ps Bs : TopCat.{0}} (σ : Ps ⟶ Bs)

/-- The inclusion `σ⁻¹ W' ⊆ σ⁻¹ W`. -/
def dirIncl {W W' : Set Bs} (h : W' ⊆ W) : TopCat.of (σ ⁻¹' W' : Set Ps) ⟶ TopCat.of (σ ⁻¹' W : Set Ps) :=
  inclAN (T := Ps) (Set.preimage_mono h)

variable (k : Type) [Field k] (n : ℕ)

/-- **The presheaf `W ↦ H^n(σ⁻¹ W; k)`.** -/
def dirImPre : Bs.Presheaf (ModuleCat.{0} k) where
  obj W := ModuleCat.of k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (σ ⁻¹' (W.unop : Set Bs) : Set Ps))) n)
  map f := ModuleCat.ofHom (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ f.unop.le)) n)
  map_id W := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_id]
    rw [show dirIncl σ (𝟙 W).unop.le = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, ConstCoh.Hmap_id]
  map_comp f g := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ← ConstCoh.Hmap_comp,
      ← Functor.map_comp]
    rfl

variable {k n}

lemma dirImPre_map_apply {W W' : Opens Bs} (i : W' ⟶ W)
    (s : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (σ ⁻¹' (W : Set Bs) : Set Ps))) n) :
    (dirImPre σ k n).map i.op s = ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ i.le)) n s := rfl

variable {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- The curve-family projection `x ↦ (x(G xᵢ₊₁))ᵢ`. -/
def curveSigma (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ) :=
  TopCat.ofHom ⟨fun x i => x (G (X i.succ)), continuous_pi fun _ => AffPt.continuous_apply _⟩

/-- **`R^{j+2} σ_* = 0` for the curve family: every stalk of the direct image presheaf vanishes.** -/
theorem curveFam_stalk_zero {nq : ℕ} (k : Type) [Field k] (q : MvPolynomial (Fin nq) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin nq) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin nq) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin nq) ℂ) (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) {H : MvPolynomial (Fin (m + 1)) ℂ}
    (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G) {z | MvPolynomial.eval z H ≠ 0}) (v : Fin m → ℂ) (j : ℕ)
    (t : (dirImPre (curveSigma G) k (j + 2)).stalk v) : t = 0 := by
  obtain ⟨U, hvU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  obtain ⟨δ, hδ, hδ0, h0⟩ := curveFam_germ_zero_open k q hq S hS lift hlift G hG hH hcov U.2 hvU j s
  let U' : Opens (TopCat.of (Fin m → ℂ)) := ⟨Metric.ball v δ, Metric.isOpen_ball⟩
  have hU' : U' ≤ U := fun w hw => hδ (Metric.ball_subset_closedBall hw)
  have hvU' : v ∈ U' := Metric.mem_ball_self hδ0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hU') v hvU']
  have hb : (Metric.ball v δ : Set (Fin m → ℂ)) ⊆ Metric.closedBall v δ := Metric.ball_subset_closedBall
  have hres : ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G) (homOfLE hU').le)) (j + 2) s = 0 := by
    have heq : dirIncl (curveSigma G) (homOfLE hU').le =
        dirIncl (curveSigma G) hb ≫ inclAN (T := TopCat.of (AffPt A)) (famBaseSet_mono G hδ) := rfl
    rw [heq]
    erw [Functor.map_comp, ConstCoh.Hmap_comp_apply, h0, map_zero]
  have hres' : ((dirImPre (curveSigma G) k (j + 2)).map (homOfLE hU').op) s = 0 := hres
  rw [hres', map_zero]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
