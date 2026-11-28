module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PrismMap
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
public import StableAdams.Topology.Homotopy.Cube.SimplexCube
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Singular and cubical homotopy groups

For a space `T` with point `t`, the simplicial homotopy group `π (Sing T) n t` (pointed simplices
modulo `RelStruct₀`) is in natural bijection with Mathlib's cubical homotopy group
`HomotopyGroup (Fin n) T t` (`singularCubicalEquiv`), via a homeomorphism of pairs
`(Δⁿ, ∂Δⁿ) ≅ (Iⁿ, ∂Iⁿ)` and the prism map `Δⁿ × I → Δⁿ⁺¹`.
-/

open CategoryTheory Simplicial
open scoped Topology.Homotopy

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace SingularCube

open SSet KanCx

variable {T : TopCat.{u}} (t : T)

/-- The vertex of `Sing T` at `t`. -/
noncomputable abbrev y0 : (TopCat.toSSet.obj T) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm t

/-- The continuous simplex of a map `Δ[n] ⟶ Sing T`. -/
noncomputable def sim {n : ℕ} (f : Δ[n] ⟶ TopCat.toSSet.obj T) :
    C(stdSimplex ℝ (Fin (n + 1)), T) :=
  T.toSSetObjEquivSet _ (yonedaEquiv f)

lemma sim_δ {n : ℕ} (f : Δ[n + 1] ⟶ TopCat.toSSet.obj T) (i : Fin (n + 2))
    (v : stdSimplex ℝ (Fin (n + 1))) :
    sim (stdSimplex.δ i ≫ f) v = sim f (stdSimplex.map (Fin.succAbove i) v) := by
  unfold sim
  rw [stdSimplex.yonedaEquiv_δ_comp]
  exact TopCat.toSSetObjEquivSet_δ_apply _ _ _

lemma toSSetObjEquiv_y0 (w : stdSimplex ℝ (Fin 1)) :
    T.toSSetObjEquivSet (Opposite.op ⦋0⦌) (y0 t) w = t :=
  (TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet (y0 t) w).symm.trans (Equiv.apply_symm_apply _ _)

lemma yonedaEquiv_const {n : ℕ} :
    yonedaEquiv (SSet.const (y0 t) : Δ[n] ⟶ TopCat.toSSet.obj T) =
      (TopCat.toSSet.obj T).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (y0 t) := rfl

lemma sim_const {n : ℕ} (z : stdSimplex ℝ (Fin (n + 1))) :
    sim (SSet.const (y0 t) : Δ[n] ⟶ TopCat.toSSet.obj T) z = t := by
  unfold sim
  rw [yonedaEquiv_const, TopCat.toSSetObjEquivSet_naturality_apply, toSSetObjEquiv_y0]

lemma sim_symm {n : ℕ} (g : C(stdSimplex ℝ (Fin (n + 1)), T)) :
    sim (yonedaEquiv.symm ((T.toSSetObjEquivSet _).symm g)) = g := by
  unfold sim
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A pointed simplex is constant on the topological boundary. -/
lemma sim_boundary {n : ℕ} (p : (TopCat.toSSet.obj T).PtSimplex n (y0 t))
    (z : stdSimplex ℝ (Fin (n + 1))) (hz : ∃ j, z.1 j = 0) : sim p.map z = t := by
  obtain ⟨j, hj⟩ := hz
  cases n with
  | zero =>
    exfalso
    have h := z.2.2
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    rw [Fin.fin_one_eq_zero j] at hj
    change z.1 0 = 1 at h
    linarith
  | succ m =>
    obtain ⟨v, rfl⟩ := exists_face_preimage j z hj
    rw [← sim_δ, PtSimplex.δ_map, sim_const]

variable (n : ℕ)

/-- The chosen homeomorphism of pairs `(Δⁿ, ∂) ≅ (Iⁿ, ∂)`. -/
noncomputable def hc : stdSimplex ℝ (Fin (n + 1)) ≃ₜ (Fin n → unitInterval) :=
  (SimplexCube.exists_simplexCubeHomeo n).choose

lemma hc_boundary (x : stdSimplex ℝ (Fin (n + 1))) :
    hc n x ∈ Cube.boundary (Fin n) ↔ ∃ j, x.1 j = 0 :=
  (SimplexCube.exists_simplexCubeHomeo n).choose_spec x

variable {t n}

lemma sim_injective {f g : Δ[n] ⟶ TopCat.toSSet.obj T} (h : sim f = sim g) : f = g :=
  yonedaEquiv.injective ((T.toSSetObjEquivSet _).injective h)

/-- The cubical loop of a pointed singular simplex. -/
noncomputable def toLoop (p : (TopCat.toSSet.obj T).PtSimplex n (y0 t)) : Ω^ (Fin n) T t :=
  ⟨(sim p.map).comp (hc n).symm, fun c hc' => sim_boundary t p _ (by
    rw [← hc_boundary]; change (hc n) ((hc n).symm c) ∈ _
    rw [Homeomorph.apply_symm_apply]; exact hc')⟩

/-- The pointed singular simplex of a cubical loop. -/
noncomputable def ofLoop (γ : Ω^ (Fin n) T t) : (TopCat.toSSet.obj T).PtSimplex n (y0 t) where
  map := yonedaEquiv.symm ((T.toSSetObjEquivSet _).symm (γ.1.comp (hc n)))
  comm := by
    cases n with
    | zero => exact boundary.hom_ext₀
    | succ m =>
      refine boundary.hom_ext fun j => ?_
      rw [← Category.assoc, boundary.ι_ι, Subcomplex.ofSimplex_ι, comp_const, comp_const]
      apply sim_injective
      ext v
      rw [sim_δ, sim_symm, sim_const]
      refine γ.2 _ ((hc_boundary _ _).2 ⟨j, ?_⟩)
      exact SingularCube.map_succAbove_apply_self j v

lemma sim_ofLoop (γ : Ω^ (Fin n) T t) : sim (ofLoop γ).map = γ.1.comp (hc n) := sim_symm _

lemma toLoop_ofLoop (γ : Ω^ (Fin n) T t) : toLoop (ofLoop γ) = γ := by
  apply Subtype.ext
  ext c
  change sim (ofLoop γ).map ((hc n).symm c) = _
  rw [sim_ofLoop]
  change γ.1 (hc n ((hc n).symm c)) = _
  rw [Homeomorph.apply_symm_apply]

lemma ofLoop_toLoop (p : (TopCat.toSSet.obj T).PtSimplex n (y0 t)) : ofLoop (toLoop p) = p := by
  ext : 1
  apply sim_injective
  rw [sim_ofLoop]
  ext z
  change sim p.map ((hc n).symm (hc n z)) = _
  rw [Homeomorph.symm_apply_apply]

/-- Pointed singular simplices are cubical loops. -/
noncomputable def loopEquiv : (TopCat.toSSet.obj T).PtSimplex n (y0 t) ≃ Ω^ (Fin n) T t where
  toFun := toLoop
  invFun := ofLoop
  left_inv := ofLoop_toLoop
  right_inv := toLoop_ofLoop

lemma prismMap_eq_of_zero {m : ℕ} (z : stdSimplex ℝ (Fin (m + 1))) (hz : z.1 0 = 0)
    (s : unitInterval) : prismMap m (z, s) = prismMap m (z, 0) := by
  apply Subtype.ext
  rw [prismMap_val, prismMap_val]
  simp only [hz, mul_zero]

/-- The value of an `(n+1)`-simplex on the prism over a boundary point, given constant higher
faces. -/
lemma sim_prism_boundary {σ : Δ[n + 1] ⟶ TopCat.toSSet.obj T}
    (h0 : ∀ z : stdSimplex ℝ (Fin (n + 1)), (∃ j, z.1 j = 0) →
      sim σ (stdSimplex.map (Fin.succAbove 0) z) = t)
    (hgt : ∀ j : Fin (n + 2), 1 < j → stdSimplex.δ j ≫ σ = SSet.const (y0 t))
    (z : stdSimplex ℝ (Fin (n + 1))) (hz : ∃ j, z.1 j = 0) (s : unitInterval) :
    sim σ (prismMap n (z, s)) = t := by
  obtain ⟨j, hj⟩ := hz
  induction j using Fin.cases with
  | zero =>
    rw [prismMap_eq_of_zero z hj, prismMap_zero]
    exact h0 z ⟨0, hj⟩
  | succ k =>
    have hw : (prismMap n (z, s)).1 k.succ.succ = 0 := by
      rw [prismMap_val]; exact hj
    obtain ⟨v, hv⟩ := exists_face_preimage _ _ hw
    rw [← hv, ← sim_δ, hgt _ (by simp [Fin.lt_def]), sim_const]

/-- **A simplicial relation gives a homotopy relative to the boundary.** -/
noncomputable def homotopyOfRel {p q : (TopCat.toSSet.obj T).PtSimplex n (y0 t)}
    (r : RelStruct₀ p q) :
    ContinuousMap.HomotopyRel (toLoop p).1 (toLoop q).1 (Cube.boundary (Fin n)) where
  toFun x := sim r.map (prismMap n ((hc n).symm x.2, x.1))
  continuous_toFun := (sim r.map).continuous.comp ((continuous_prismMap n).comp
    (((hc n).symm.continuous.comp continuous_snd).prodMk continuous_fst))
  map_zero_left c := by
    change sim r.map (prismMap n ((hc n).symm c, 0)) = sim p.map ((hc n).symm c)
    rw [prismMap_zero, ← sim_δ]
    exact congrArg (fun f => sim f ((hc n).symm c)) r.δ_castSucc_map
  map_one_left c := by
    change sim r.map (prismMap n ((hc n).symm c, 1)) = sim q.map ((hc n).symm c)
    rw [prismMap_one, ← sim_δ]
    exact congrArg (fun f => sim f ((hc n).symm c)) r.δ_succ_map
  prop' s c hc' := by
    have hb : ∃ j, ((hc n).symm c).1 j = 0 := by
      rw [← hc_boundary, Homeomorph.apply_symm_apply]; exact hc'
    change sim r.map (prismMap n ((hc n).symm c, s)) = sim p.map ((hc n).symm c)
    rw [sim_boundary t p _ hb]
    refine sim_prism_boundary (fun z hz => ?_) (fun j hj => r.δ_map_of_gt j hj) _ hb s
    rw [← sim_δ]
    have := congrArg (fun f => sim f z) r.δ_castSucc_map
    exact this.trans (sim_boundary t p z hz)

instance (m : ℕ) : CompactSpace (stdSimplex ℝ (Fin (m + 1))) :=
  isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (m + 1)))

/-- The prism map, bundled. -/
noncomputable def prismC (m : ℕ) : C(stdSimplex ℝ (Fin (m + 1)) × unitInterval,
    stdSimplex ℝ (Fin (m + 2))) := ⟨prismMap m, continuous_prismMap m⟩

lemma isQuotientMap_prismMap (m : ℕ) : Topology.IsQuotientMap (prismC m) :=
  ((continuous_prismMap m).isClosedMap).isQuotientMap (continuous_prismMap m)
    (prismMap_surjective m)

/-- **A homotopy relative to the boundary gives a simplicial relation.** -/
noncomputable def relOfHomotopy {p q : (TopCat.toSSet.obj T).PtSimplex n (y0 t)}
    (F : ContinuousMap.HomotopyRel (toLoop p).1 (toLoop q).1 (Cube.boundary (Fin n))) :
    RelStruct₀ p q := by
  let g : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, T) :=
    ⟨fun x => F (x.2, hc n x.1), F.continuous.comp (continuous_snd.prodMk
      ((hc n).continuous.comp continuous_fst))⟩
  have hbd : ∀ (z : stdSimplex ℝ (Fin (n + 1))) (s : unitInterval), (∃ j, z.1 j = 0) →
      g (z, s) = t := by
    intro z s hz
    have hb : hc n z ∈ Cube.boundary (Fin n) := (hc_boundary n z).2 hz
    exact (F.prop' s _ hb).trans ((toLoop p).2 _ hb)
  have hfac : Function.FactorsThrough g (prismC n) := by
    intro a b hab
    obtain ⟨h1, h2 | h2⟩ := prismMap_inj hab
    · rw [show a = b from Prod.ext h1 h2]
    · rw [hbd _ _ ⟨0, h2⟩, hbd _ _ ⟨0, h1 ▸ h2⟩]
  let G := (isQuotientMap_prismMap n).lift g hfac
  have hG : ∀ x, G (prismMap n x) = g x := fun x =>
    congrArg (fun φ : C(_, T) => φ x) ((isQuotientMap_prismMap n).lift_comp g hfac)
  exact {
    map := yonedaEquiv.symm ((T.toSSetObjEquivSet _).symm G)
    δ_castSucc_map := by
      apply sim_injective
      ext v
      rw [sim_δ, sim_symm]
      change G (stdSimplex.map (Fin.succAbove 0) v) = sim p.map v
      rw [← prismMap_zero, hG]
      change F (0, hc n v) = _
      rw [F.apply_zero]
      change sim p.map ((hc n).symm (hc n v)) = _
      rw [Homeomorph.symm_apply_apply]
    δ_succ_map := by
      apply sim_injective
      ext v
      rw [sim_δ, sim_symm]
      change G (stdSimplex.map (Fin.succAbove 1) v) = sim q.map v
      rw [← prismMap_one, hG]
      change F (1, hc n v) = _
      rw [F.apply_one]
      change sim q.map ((hc n).symm (hc n v)) = _
      rw [Homeomorph.symm_apply_apply]
    δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj => by
      apply sim_injective
      ext v
      rw [sim_δ, sim_symm, sim_const]
      obtain ⟨⟨z, s⟩, hzs⟩ := prismMap_surjective n (stdSimplex.map (Fin.succAbove j) v)
      rw [← hzs, hG]
      refine hbd z s ?_
      have hj0 : (prismMap n (z, s)).1 j = 0 := by
        rw [hzs]; exact map_succAbove_apply_self j v
      obtain ⟨k, rfl⟩ : ∃ k : Fin n, j = k.succ.succ := by
        rcases j with ⟨j, hjlt⟩
        refine ⟨⟨j - 2, by simp [Fin.lt_def] at hj; omega⟩, ?_⟩
        ext; simp [Fin.lt_def] at hj ⊢; omega
      exact ⟨k.succ, hj0⟩ }

/-- The relations correspond. -/
lemma rel_iff (p q : (TopCat.toSSet.obj T).PtSimplex n (y0 t)) :
    Nonempty (RelStruct₀ p q) ↔
      (toLoop p).1.HomotopicRel (toLoop q).1 (Cube.boundary (Fin n)) :=
  ⟨fun ⟨r⟩ => ⟨homotopyOfRel r⟩, fun ⟨F⟩ => ⟨relOfHomotopy F⟩⟩

/-- **The singular–cubical comparison**: `π (Sing T) n t ≃ π_n(T, t)`. -/
noncomputable def singularCubicalEquiv :
    π (TopCat.toSSet.obj T) n (y0 t) ≃ HomotopyGroup (Fin n) T t :=
  Quotient.congr loopEquiv fun p q => rel_iff p q

lemma singularCubicalEquiv_mk (p : (TopCat.toSSet.obj T).PtSimplex n (y0 t)) :
    singularCubicalEquiv (π.mk p) = Quotient.mk _ (toLoop p) := rfl

lemma y0_map {T' : TopCat.{u}} (f : T ⟶ T') :
    (TopCat.toSSet.map f).app _ (y0 t) = y0 (f t) := rfl

/-- **Naturality of the singular–cubical comparison.** -/
theorem singularCubicalEquiv_naturality {T' : TopCat.{u}} (f : T ⟶ T')
    (a : π (TopCat.toSSet.obj T) n (y0 t)) :
    singularCubicalEquiv (mapπ (TopCat.toSSet.map f) (y0_map f) a) =
      homotopyGroupMap (Fin n) f.hom t (singularCubicalEquiv a) := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  rw [mapπ_mk, singularCubicalEquiv_mk, singularCubicalEquiv_mk, homotopyGroupMap_mk]
  congr 1

end SingularCube

end StableAdams.GammaSpaceHomotopyTheory
