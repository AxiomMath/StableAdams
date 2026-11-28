module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.ConeSphereEquiv
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SimplicialSpace
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.IntervalCone
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic `D^n` and `S` as split interval cones

* `labHomeo`: the surjective labels `SurjLab s` are `StableAdams.SimplicialSpaceRealization.Lab s`, by the
  identity on the underlying ordinal map.
* `DConeIso n : (Dover SpecC n).ptSimp ≅ StableAdams.SimplicialSpaceRealization.cone (punctIncl n)`: the actual analytic
  points of the cone scheme `D^n` are, naturally in all simplicial operators, the split
  interval cone on `ℂ^n ∖ 0 ↪ ℂ^n`; basepoint ↦ `.inl ()`, affine `a` ↦ `.inr (.inl a)`, mixed
  `(l, u)` ↦ `.inr (.inr (l, u))`. For positive `n` this is `gradedD SpecC n` (`gradedD_succ`).
* `SConeHomeo s`: degreewise, the analytic points of `S` (`(sphereSplitS SpecC).toOver.ptSimp`) are
  the cone points of `sTerm : ℂ ∖ 0 ⟶ *`, compatibly with all simplicial operators
  (`SConeHomeo_natural`).
* `zg`, `zh`, `zSquare`: the collapse square `(id_{ℂ∖0}, terminal_ℂ)` as one-factor families.
* `mconeHomeo f : StableAdams.SimplicialSpaceRealization.MCone f ≃ₜ StableAdams.AlgebraicPermutativeCategories.Cone f`,
  the identity on representatives (`mcBase ↦ Cone.tip`, `mcA a ↦ coneEnd (inr a)`,
  `mcU u t ↦ cyl u t`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial Topology unitInterval

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### Labels -/

/-- The surjective labels are the labels `Lab s` (identity on the ordinal map). -/
def labHomeo (s : SimplexCategory) : SurjLab s ≃ₜ StableAdams.SimplicialSpaceRealization.Lab s :=
  (show SurjLab s ≃ StableAdams.SimplicialSpaceRealization.Lab s from
    { toFun := fun a => ⟨a.1, a.2⟩, invFun := fun a => ⟨a.1, a.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }).toHomeomorphOfDiscrete

@[simp] lemma labHomeo_val (s : SimplexCategory) (a : SurjLab s) : (labHomeo s a).1 = a.1 := rfl

@[simp] lemma labHomeo_symm_val (s : SimplexCategory) (a : StableAdams.SimplicialSpaceRealization.Lab s) :
    ((labHomeo s).symm a).1 = a.1 := rfl

/-! ### `D^n` -/

variable (n : ℕ)

/-- Degreewise homeomorphism `P(D^n_s) ≃ₜ ConePt s` of the cone on `ℂ^n ∖ 0 ↪ ℂ^n`. -/
def DConeHomeo (s : SimplexCategory) :
    (Dover SpecC n).ptSimp.obj (op s) ≃ₜ StableAdams.SimplicialSpaceRealization.ConePt (U := Upunct n) (A := Fin n → ℂ) s :=
  (DPtHomeo n s).trans (Homeomorph.sumCongr (Homeomorph.refl Unit)
    (Homeomorph.sumCongr (Homeomorph.refl _) (Homeomorph.prodCongr (labHomeo s) (Homeomorph.refl _))))

variable {n}

lemma DConeHomeo_symm (s : SimplexCategory) (p : DCoord n s) :
    DConeHomeo n s ((DPtHomeo n s).symm p) =
      Sum.map id (Sum.map id (Prod.map (labHomeo s) id)) p := by
  show Homeomorph.sumCongr _ _ (DPtHomeo n s ((DPtHomeo n s).symm p)) = _
  rw [Homeomorph.apply_symm_apply]
  rcases p with ⟨⟩ | a | ⟨l, v⟩ <;> rfl

/-- Analytic `D^n`, naturality: the degreewise
homeomorphisms intertwine the actual analytic operators with the cone operators `coneMapFun`. -/
theorem DConeHomeo_natural {r s : SimplexCategory} (θ : r ⟶ s) (x : (Dover SpecC n).ptSimp.obj (op s)) :
    DConeHomeo n r ((Dover SpecC n).ptSimp.map θ.op x) =
      StableAdams.SimplicialSpaceRealization.coneMapFun (punctIncl n) θ (DConeHomeo n s x) := by
  obtain ⟨p, rfl⟩ := (DPtHomeo n s).symm.surjective x
  rw [DConeHomeo_symm]
  rcases p with ⟨⟩ | a | ⟨l, v⟩
  · show DConeHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inl ()))) = _
    rw [show DOp θ ((DPtHomeo n s).symm (Sum.inl ())) = (DPtHomeo n r).symm (Sum.inl ()) from
      ((DPtHomeo n r).symm_apply_eq.mpr (DPt_op_base θ).symm).symm, DConeHomeo_symm]
    rfl
  · show DConeHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inl a)))) = _
    rw [show DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inl a))) = (DPtHomeo n r).symm (Sum.inr (Sum.inl a)) from
      ((DPtHomeo n r).symm_apply_eq.mpr (DPt_op_end θ a).symm).symm, DConeHomeo_symm]
    rfl
  · show DConeHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inr (l, v))))) = _
    simp only [Sum.map_inr, Prod.map]
    by_cases h : Function.Surjective (θ ≫ l.1)
    · rw [show DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inr (l, v)))) =
          (DPtHomeo n r).symm (Sum.inr (Sum.inr (⟨θ ≫ l.1, h⟩, v))) from
        ((DPtHomeo n r).symm_apply_eq.mpr (DPt_op_mixed_surj θ l v h).symm).symm, DConeHomeo_symm]
      simp only [StableAdams.SimplicialSpaceRealization.coneMapFun]
      split_ifs with h' h'' <;> first | rfl | (exact absurd h h') | (exact absurd h' h) | (exact absurd h1 h'') | (exact absurd h'' h1)
    · by_cases h1 : (θ ≫ l.1) 0 = 1
      · rw [show DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inr (l, v)))) =
            (DPtHomeo n r).symm (Sum.inr (Sum.inl (v : Fin n → ℂ))) from
          ((DPtHomeo n r).symm_apply_eq.mpr (DPt_op_mixed_one θ l v h h1).symm).symm, DConeHomeo_symm]
        simp only [StableAdams.SimplicialSpaceRealization.coneMapFun]
        split_ifs with h' h'' <;> first | rfl | (exact absurd h' h) | (exact absurd h1 h'') | (exact absurd h'' h1)
      · rw [show DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inr (l, v)))) =
            (DPtHomeo n r).symm (Sum.inl ()) from
          ((DPtHomeo n r).symm_apply_eq.mpr (DPt_op_mixed_zero θ l v h h1).symm).symm, DConeHomeo_symm]
        simp only [StableAdams.SimplicialSpaceRealization.coneMapFun]
        split_ifs with h' h'' <;> first | rfl | (exact absurd h' h) | (exact absurd h1 h'') | (exact absurd h'' h1)

variable (n)

/-- Analytic `D^n`: the actual analytic point
simplicial space of `D^n` is naturally isomorphic to the cone `C(ℂ^n ∖ 0 ↪ ℂ^n)`. -/
def DConeIso : (Dover SpecC n).ptSimp ≅ StableAdams.SimplicialSpaceRealization.cone (punctIncl n) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (DConeHomeo n s.unop)) fun {s r} θ => by
    ext x
    exact DConeHomeo_natural θ.unop x

lemma DConeIso_hom_app (s : SimplexCategory) (x : (Dover SpecC n).ptSimp.obj (op s)) :
    (DConeIso n).hom.app (op s) x = DConeHomeo n s x := rfl

/-- The isomorphism is based: the basepoint goes to the cone basepoint. -/
lemma DConeHomeo_base (s : SimplexCategory) : DConeHomeo n s ((DPtHomeo n s).symm (Sum.inl ())) = Sum.inl () := by
  rw [DConeHomeo_symm]; rfl

/-! ### `S` -/

/-- The terminal map `ℂ ∖ 0 ⟶ *`. -/
abbrev sTerm : C(Upunct 1, Unit) := ConeTop.toPt (Upunct 1)

/-- Degreewise homeomorphism `P(S_s) ≃ₜ ConePt s` of the cone on `ℂ ∖ 0 ⟶ *`. -/
def SConeHomeo (s : SimplexCategory) :
    (sphereSplitS SpecC).toOver.ptSimp.obj (op s) ≃ₜ StableAdams.SimplicialSpaceRealization.ConePt (U := Upunct 1) (A := Unit) s :=
  (SPtHomeo s).trans (Homeomorph.sumCongr (Homeomorph.refl Unit)
    (Homeomorph.sumCongr (Homeomorph.refl _) (Homeomorph.prodCongr (labHomeo s) (Homeomorph.refl _))))

lemma SConeHomeo_symm (s : SimplexCategory) (p : SCoord s) :
    SConeHomeo s ((SPtHomeo s).symm p) = Sum.map id (Sum.map id (Prod.map (labHomeo s) id)) p := by
  show Homeomorph.sumCongr _ _ (SPtHomeo s ((SPtHomeo s).symm p)) = _
  rw [Homeomorph.apply_symm_apply]
  rcases p with ⟨⟩ | a | ⟨l, v⟩ <;> rfl

theorem SConeHomeo_natural {r s : SimplexCategory} (θ : r ⟶ s)
    (x : (sphereSplitS SpecC).toOver.ptSimp.obj (op s)) :
    SConeHomeo r ((sphereSplitS SpecC).toOver.ptSimp.map θ.op x) =
      StableAdams.SimplicialSpaceRealization.coneMapFun sTerm θ (SConeHomeo s x) := by
  obtain ⟨p, rfl⟩ := (SPtHomeo s).symm.surjective x
  rw [SConeHomeo_symm]
  rcases p with ⟨⟩ | ⟨⟩ | ⟨l, v⟩
  · show SConeHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inl ()))) = _
    rw [show SOp θ ((SPtHomeo s).symm (Sum.inl ())) = (SPtHomeo r).symm (Sum.inl ()) from
      ((SPtHomeo r).symm_apply_eq.mpr (SPt_op_base θ).symm).symm, SConeHomeo_symm]
    rfl
  · show SConeHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inl ())))) = _
    rw [show SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inl ()))) = (SPtHomeo r).symm (Sum.inr (Sum.inl ())) from
      ((SPtHomeo r).symm_apply_eq.mpr (SPt_op_end θ).symm).symm, SConeHomeo_symm]
    rfl
  · show SConeHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inr (l, v))))) = _
    simp only [Sum.map_inr, Prod.map]
    by_cases h : Function.Surjective (θ ≫ l.1)
    · rw [show SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inr (l, v)))) =
          (SPtHomeo r).symm (Sum.inr (Sum.inr (⟨θ ≫ l.1, h⟩, v))) from
        ((SPtHomeo r).symm_apply_eq.mpr (SPt_op_mixed_surj θ l v h).symm).symm, SConeHomeo_symm]
      simp only [StableAdams.SimplicialSpaceRealization.coneMapFun]
      split_ifs with h' h'' <;> first | rfl | (exact absurd h h') | (exact absurd h' h) | (exact absurd h1 h'') | (exact absurd h'' h1)
    · by_cases h1 : (θ ≫ l.1) 0 = 1
      · rw [show SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inr (l, v)))) =
            (SPtHomeo r).symm (Sum.inr (Sum.inl ())) from
          ((SPtHomeo r).symm_apply_eq.mpr (SPt_op_mixed_one θ l v h h1).symm).symm, SConeHomeo_symm]
        simp only [StableAdams.SimplicialSpaceRealization.coneMapFun]
        split_ifs with h' h'' <;> first | rfl | (exact absurd h' h) | (exact absurd h1 h'') | (exact absurd h'' h1)
      · rw [show SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inr (l, v)))) =
            (SPtHomeo r).symm (Sum.inl ()) from
          ((SPtHomeo r).symm_apply_eq.mpr (SPt_op_mixed_zero θ l v h h1).symm).symm, SConeHomeo_symm]
        simp only [StableAdams.SimplicialSpaceRealization.coneMapFun]
        split_ifs with h' h'' <;> first | rfl | (exact absurd h' h) | (exact absurd h1 h'') | (exact absurd h'' h1)

/-! ### The collapse square -/

/-- The collapse square `(id_{ℂ∖0}, terminal_ℂ)` as one-factor families. -/
abbrev zg : ∀ _ : Unit, C(Upunct 1, Upunct 1) := fun _ => ContinuousMap.id _
abbrev zh : ∀ _ : Unit, C(Fin 1 → ℂ, Unit) := fun _ => ContinuousMap.const _ ()

lemma zSquare : ∀ (j : Unit) (x : Upunct 1), zh j (punctIncl 1 x) = sTerm (zg j x) := fun _ _ => rfl

/-! ### The mapping-cone presentation bridge -/

section bridge

universe u

variable {U A : Type u} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

/-- `MCone f → Cone f`, the identity on representatives. -/
def mconeToCone : C(StableAdams.SimplicialSpaceRealization.MCone f, Cone f) :=
  ⟨Quot.lift (Quot.mk (ConeRel f)) (fun p q r => by
      cases r with
      | zero x => exact Quot.sound (ConeRel.tip x)
      | one x => exact Quot.sound (ConeRel.base x)),
    continuous_quot_lift _ continuous_quot_mk⟩

/-- `Cone f → MCone f`, the identity on representatives. -/
def coneToMCone : C(Cone f, StableAdams.SimplicialSpaceRealization.MCone f) :=
  ⟨Quot.lift (Quot.mk (StableAdams.SimplicialSpaceRealization.MRel f)) (fun p q r => by
      cases r with
      | tip x => exact Quot.sound (StableAdams.SimplicialSpaceRealization.MRel.zero x)
      | base x => exact Quot.sound (StableAdams.SimplicialSpaceRealization.MRel.one x)),
    continuous_quot_lift _ continuous_quot_mk⟩

/-- Cone bridge: the mapping cone `MCone` and the
local cone are the same quotient of `* ⊔ A ⊔ (U × I)`, by the identity on representatives. -/
def mconeHomeo : StableAdams.SimplicialSpaceRealization.MCone f ≃ₜ Cone f where
  toFun := mconeToCone f
  invFun := coneToMCone f
  left_inv p := by obtain ⟨q, rfl⟩ := Quot.exists_rep p; rfl
  right_inv p := by obtain ⟨q, rfl⟩ := Quot.exists_rep p; rfl
  continuous_toFun := (mconeToCone f).continuous
  continuous_invFun := (coneToMCone f).continuous

variable {f}

@[simp] lemma mconeHomeo_base : mconeHomeo f StableAdams.SimplicialSpaceRealization.mcBase = Cone.tip f := rfl

@[simp] lemma mconeHomeo_mcA (a : A) : mconeHomeo f (StableAdams.SimplicialSpaceRealization.mcA a) = ConeTop.coneEnd f (Sum.inr a) := rfl

@[simp] lemma mconeHomeo_mcU (x : U) (t : I) : mconeHomeo f (StableAdams.SimplicialSpaceRealization.mcU x t) = ConeTop.cyl f x t := rfl

end bridge

end

end StableAdams.AlgebraicPermutativeCategories
