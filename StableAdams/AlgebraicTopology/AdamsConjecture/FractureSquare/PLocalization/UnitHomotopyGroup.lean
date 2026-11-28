module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of the unit calculation for `𝒫_p`

For a simplicial set `K`, the unit `ϑ = (varthetaNat p).app K : K ⟶ 𝒫_p K` and the topological
unit `thetaPU p K : |K| ⟶ PUp p K`:

* `epsPU_varthetaR'`: the counit `|Sing PUp| → PUp` after the realized unit `|ϑ|` is the
  topological unit (no Kan hypothesis);
* `transportE1`, `transportE2`: the isomorphisms on `π_{k+2}` induced by the counit and by the
  realization of a weak equivalence `g : 𝒫_p K ⟶ L`;
* `transport_pi`: for `K` with a vertex `x`, simply connected realization and finitely generated
  integral homology, and `r = |g| ∘ |ϑ|`, an isomorphism `π_{k+2}(|K|) ⊗ ℤ_(p) ≅ π_{k+2}(|L|)`
  sending `t ⊗ 1` to `r_* t`.
-/

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Topology TensorProduct

noncomputable section

universe w'

namespace StableAdams.ArithmeticFractureSquare.ModP

variable (p : ℕ) [_root_.Fact p.Prime]

/-! ### Transport of the topological unit calculation -/

section Transport

variable (K : SSet.{0})

lemma varthetaNat_app' : (varthetaNat p).app K = sSetTopAdj.homEquiv _ _ (thetaPU p K) := by
  rw [sSetTopAdj.homEquiv_unit]
  rfl

/-- **The counit after the realized unit is the topological unit**, for every simplicial set. -/
lemma epsPU_varthetaR' :
    (sSetTopAdj.counit.app (PUp p K)).hom.comp (SSet.toTop.map ((varthetaNat p).app K)).hom =
      (thetaPU p K).hom := by
  have := sSetTopAdj.homEquiv_counit (g := sSetTopAdj.homEquiv _ _ (thetaPU p K))
  simp only [Equiv.symm_apply_apply] at this
  rw [varthetaNat_app']
  exact (congrArg TopCat.Hom.hom this).symm

variable {K} {L : SSet.{0}} (g : (pUFunctor p).obj K ⟶ L) (hg : SSetW.IsWeakEquivalence g)
  (x : K _⦋0⦌) [SimplyConnectedSpace (SSet.toTop.obj K)]
  (hH : ∀ k : ℕ, Module.Finite ℤ
    (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{0} ℤ) (TopCat.of (SSet.toTop.obj K)) k))

/-- The counit on the unit homotopy groups. -/
def transportE1 (k : ℕ) :
    Additive (π_ (k + 2) (SSet.toTop.obj ((pUFunctor p).obj K))
        ((SSet.toTop.map ((varthetaNat p).app K)).hom (vPt K x))) ≃+
      Additive (π_ (k + 2) (PUp p K) ((thetaPU p K).hom (vPt K x))) :=
  have hε : (sSetTopAdj.counit.app (PUp p K)).hom
      ((SSet.toTop.map ((varthetaNat p).app K)).hom (vPt K x)) = (thetaPU p K).hom (vPt K x) :=
    DFunLike.congr_fun (epsPU_varthetaR' p K) (vPt K x)
  MulEquiv.toAdditive (MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
    (sSetTopAdj.counit.app (PUp p K)).hom hε) (bijective_sffc01_transport _ _ hε
      (bij_sffc01_of_weakHE (KanQuillen.isWeakHomotopyEquivalence_counit _) (k + 1) _)))

/-- The realized weak map on the unit homotopy groups. -/
def transportE2 (k : ℕ) :
    Additive (π_ (k + 2) (SSet.toTop.obj ((pUFunctor p).obj K))
        ((SSet.toTop.map ((varthetaNat p).app K)).hom (vPt K x))) ≃+
      Additive (π_ (k + 2) (SSet.toTop.obj L)
        ((SSet.toTop.map g).hom ((SSet.toTop.map ((varthetaNat p).app K)).hom (vPt K x)))) :=
  MulEquiv.toAdditive (MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
    (SSet.toTop.map g).hom rfl) (bij_sffc01_of_weakHE hg (k + 1) _))

include hg hH in
theorem transport_pi (r : C(SSet.toTop.obj K, SSet.toTop.obj L))
    (hr : r = (SSet.toTop.map g).hom.comp (SSet.toTop.map ((varthetaNat p).app K)).hom) (k : ℕ) :
    ∃ e : Additive (π_ (k + 2) (SSet.toTop.obj K) (vPt K x)) ⊗[ℤ] PLocal.R p ≃+
        Additive (π_ (k + 2) (SSet.toTop.obj L) (r (vPt K x))),
      ∀ t, e (t ⊗ₜ 1) = Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r rfl (Additive.toMul t)) := by
  subst hr
  obtain ⟨hψ, -, -⟩ := pU_endpoint_general p K x hH
  obtain ⟨ψ, hψ⟩ := hψ k
  refine ⟨ψ.trans ((transportE1 p x k).symm.trans (transportE2 p g hg x k)), fun t => ?_⟩
  have h1 : transportE1 p x k (Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map
      (SSet.toTop.map ((varthetaNat p).app K)).hom rfl (Additive.toMul t))) = ψ (t ⊗ₜ 1) := by
    rw [hψ t]
    apply Additive.toMul.injective
    change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (sSetTopAdj.counit.app (PUp p K)).hom _
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (SSet.toTop.map ((varthetaNat p).app K)).hom rfl (Additive.toMul t)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (thetaPU p K).hom rfl (Additive.toMul t)
    exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply (sSetTopAdj.counit.app (PUp p K)).hom _
      (SSet.toTop.map ((varthetaNat p).app K)).hom rfl _).trans
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (epsPU_varthetaR' p K) _ _ _)
  simp only [AddEquiv.trans_apply]
  rw [← h1, AddEquiv.symm_apply_apply]
  apply Additive.toMul.injective
  change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (SSet.toTop.map g).hom rfl
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (SSet.toTop.map ((varthetaNat p).app K)).hom rfl (Additive.toMul t)) = _
  exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply (SSet.toTop.map g).hom rfl _ rfl _

end Transport

end StableAdams.ArithmeticFractureSquare.ModP
