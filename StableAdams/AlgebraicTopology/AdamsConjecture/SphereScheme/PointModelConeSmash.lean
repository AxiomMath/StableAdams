module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModel
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.DegreewiseSmash
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The point-space sphere model is the degreewise smash of interval cones

For a label space `G` and `n > 0` (indexed `n + 1`), the point-space model
`sphereModel (n + 1) G` of `𝒮^{n+1}` (`StableAdams.ArithmeticFractureSquare.TeichFrob.sphereModel`, degree `s`:
`pt ⨿ (pt ⨿ Mixed s × G)^{n+1}` with the product topology) is isomorphic, as a simplicial
topological space, to the degreewise `k`-product smash of split interval cones
`StableAdams.SimplicialSpaceRealization.coneSmash` of the constant maps `G → pt` (`coneIso`). For a locally compact
Hausdorff `G` the two degree-`s` spaces are homeomorphic because the finite product of the locally
compact Hausdorff spaces `pt ⨿ Mixed s × G` is its own `k`-ification and the fat wedge of the
cone smash is the clopen basepoint summand.

* `isMixed_iff_surjective`, `mixLab`, `labMix`: mixed labels are the surjective labels `Lab s`;
* `cmp`, `unc`: one coordinate, `pt ⨿ Mixed s × G ≅ (cone point) ∖ *`;
* `pw`, `pwInv`, `pwHomeo`: the degreewise homeomorphism; `pw_powMap`: compatibility with the
  simplicial operators;
* **`coneIso G n : sphereModel (n + 1) G ≅ coneSmash (fun _ => G → pt)`**.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.TeichFrob

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereReal

/-- Generic support: a sum of weakly locally compact spaces is weakly locally compact. -/
instance weaklyLocallyCompactSpace_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace X] [WeaklyLocallyCompactSpace Y] :
    WeaklyLocallyCompactSpace (X ⊕ Y) where
  exists_compact_mem_nhds := by
    rintro (x | y)
    · obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
      exact ⟨Sum.inl '' K, hK.image continuous_inl,
        IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hKx⟩
    · obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds y
      exact ⟨Sum.inr '' K, hK.image continuous_inr,
        IsOpenEmbedding.inr.isOpenMap.image_mem_nhds hKx⟩

/-! ### Mixed labels are surjective labels -/

section Labels

variable {x : SimplexCategory}

theorem isMixed_iff_surjective (a : x ⟶ StableAdams.SimplicialSpaceRealization.one) : IsMixed a ↔ Function.Surjective a := by
  constructor
  · rintro ⟨h0, h1⟩ y
    simp only [IsZeroLabel, IsOneLabel, not_forall] at h0 h1
    obtain ⟨i, hi⟩ := h0
    obtain ⟨j, hj⟩ := h1
    rcases StableAdams.SimplicialSpaceRealization.fin2_cases y with rfl | rfl
    · exact ⟨j, (StableAdams.SimplicialSpaceRealization.fin2_cases _).resolve_right hj⟩
    · exact ⟨i, (StableAdams.SimplicialSpaceRealization.fin2_cases _).resolve_left hi⟩
  · intro h
    obtain ⟨i, hi⟩ := h 0
    obtain ⟨j, hj⟩ := h 1
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · have := h0 j
      change a j = 0 at this
      rw [hj] at this
      exact absurd this (by decide)
    · have := h1 i
      change a i = 1 at this
      rw [hi] at this
      exact absurd this (by decide)

/-- A mixed label as a surjective label. -/
def mixLab (m : Mixed x) : StableAdams.SimplicialSpaceRealization.Lab x := ⟨m.a, (isMixed_iff_surjective _).1 m.mixed⟩

/-- A surjective label as a mixed label. -/
def labMix (l : StableAdams.SimplicialSpaceRealization.Lab x) : Mixed x := ⟨l.1, (isMixed_iff_surjective _).2 l.2⟩

@[simp] theorem labMix_mixLab (m : Mixed x) : labMix (mixLab m) = m := rfl

@[simp] theorem mixLab_labMix (l : StableAdams.SimplicialSpaceRealization.Lab x) : mixLab (labMix l) = l := rfl

end Labels

/-! ### One coordinate -/

section Coordinate

variable (G : Type u) [TopologicalSpace G]

/-- The constant map `G → pt`, whose cone is the one-factor sphere `𝒮`. -/
def toPt : C(G, PUnit.{u+1}) := ⟨fun _ => PUnit.unit, continuous_const⟩

/-- The constant family of `n` copies of `G → pt`. -/
abbrev ptFam (n : ℕ) : Fin n → C(G, PUnit.{u+1}) := fun _ => toPt G

variable {G} {x : SimplexCategory}

/-- Cone points of `G → pt` in degree `x`. -/
abbrev CPt (G : Type u) [TopologicalSpace G] (x : SimplexCategory) : Type u :=
  StableAdams.SimplicialSpaceRealization.ConePt (U := G) (A := PUnit.{u+1}) x

/-- A non-basepoint coordinate as a cone point: the `a = 1` vertex goes to the point of `A`. -/
def cmp : Comp G x → CPt G x
  | .inl _ => .inr (.inl PUnit.unit)
  | .inr (m, g) => .inr (.inr (mixLab m, g))

/-- A possibly-basepoint coordinate as a cone point. -/
def cmpB : PUnit.{u+1} ⊕ Comp G x → CPt G x
  | .inl _ => .inl ()
  | .inr c => cmp c

/-- The inverse coordinate map, the basepoint going to `inl`. -/
def unc : CPt G x → PUnit.{u+1} ⊕ Comp G x
  | .inl _ => .inl ⟨⟩
  | .inr (.inl _) => .inr (.inl ⟨⟩)
  | .inr (.inr (l, g)) => .inr (.inr (labMix l, g))

theorem unc_cmp (c : Comp G x) : unc (cmp c) = .inr c := by
  rcases c with ⟨⟩ | ⟨m, g⟩ <;> rfl

theorem cmp_of_unc_eq_inr {p : CPt G x} {c : Comp G x} (h : unc p = .inr c) : cmp c = p := by
  rcases p with _ | ⟨⟩ | ⟨l, g⟩
  · exact absurd h (by simp [unc])
  · simp only [unc, Sum.inr.injEq] at h
    subst h
    rfl
  · simp only [unc, Sum.inr.injEq] at h
    subst h
    rfl

theorem eq_inl_of_unc_eq_inl {p : CPt G x} {q : PUnit.{u+1}} (h : unc p = .inl q) :
    p = .inl () := by
  rcases p with ⟨⟩ | ⟨⟩ | ⟨l, g⟩
  · rfl
  · exact absurd h (by simp [unc])
  · exact absurd h (by simp [unc])

theorem continuous_cmp : Continuous (cmp (G := G) (x := x)) := by
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  refine continuous_prod_of_discrete_left.2 fun m => ?_
  exact continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))

theorem continuous_unc : Continuous (unc (G := G) (x := x)) := by
  refine continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨continuous_const, ?_⟩⟩
  refine continuous_prod_of_discrete_left.2 fun l => ?_
  exact continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))

/-- **Compatibility of one coordinate with the simplicial operators.** -/
theorem coneMapFun_cmp {y : SimplexCategory} (θ : y ⟶ x) (c : Comp G x) :
    StableAdams.SimplicialSpaceRealization.coneMapFun (toPt G) θ (cmp c) = cmpB (compMap θ c) := by
  rcases c with ⟨⟩ | ⟨m, g⟩
  · rfl
  · by_cases hm : IsMixed (θ ≫ m.a)
    · have hs : Function.Surjective (θ ≫ (mixLab m).1) := (isMixed_iff_surjective _).1 hm
      simp only [cmp, StableAdams.SimplicialSpaceRealization.coneMapFun, hs, ↓reduceDIte, compMap, hm, cmpB]
      rfl
    · have hs : ¬ Function.Surjective (θ ≫ (mixLab m).1) :=
        fun h => hm ((isMixed_iff_surjective _).2 h)
      have hc := StableAdams.SimplicialSpaceRealization.const_of_not_surjective (θ ≫ (mixLab m).1) hs
      by_cases h0 : IsZeroLabel (θ ≫ m.a)
      · have h01 : ¬ (θ ≫ (mixLab m).1) 0 = 1 := by
          have := h0 0
          change (θ ≫ m.a) 0 = 0 at this
          change ¬ (θ ≫ m.a) 0 = 1
          rw [this]
          decide
        simp only [cmp, StableAdams.SimplicialSpaceRealization.coneMapFun, hs, ↓reduceDIte, h01, ↓reduceIte, compMap,
          hm, h0, cmpB]
      · have h1 : (θ ≫ (mixLab m).1) 0 = 1 := by
          simp only [IsZeroLabel, not_forall] at h0
          obtain ⟨i, hi⟩ := h0
          have hi' : (θ ≫ (mixLab m).1) i = 1 := (StableAdams.SimplicialSpaceRealization.fin2_cases _).resolve_left hi
          rw [← hi', hc i]
        simp only [cmp, StableAdams.SimplicialSpaceRealization.coneMapFun, hs, ↓reduceDIte, h1, ↓reduceIte, compMap,
          hm, h0, cmpB]

end Coordinate

/-! ### The degreewise homeomorphism -/

section Degree

variable (G : Type u) [TopologicalSpace G] (n : ℕ) {x : SimplexCategory}

/-- Degree `x` of the cone smash `⋀_{j < n} C(G → pt)`. -/
abbrev DPtG (x : SimplexCategory) : Type u :=
  StableAdams.SimplicialSpaceRealization.DPt (U := fun _ : Fin n => G) (A := fun _ => PUnit.{u+1}) x

variable {G n}

/-- `pt ⨿ (S'_x)^n → ⋀ⱼ C(G → pt)_x`. -/
def pw : Pow G n x → DPtG G n x
  | .inl _ => StableAdams.SimplicialSpaceRealization.smashBase _ _
  | .inr f => StableAdams.SimplicialSpaceRealization.smashOf fun j => cmp (f j)

/-- The inverse `⋀ⱼ C(G → pt)_x → pt ⨿ (S'_x)^n`: collapse as soon as one coordinate is `*`. -/
def pwInv : DPtG G n x → Pow G n x :=
  Quot.lift (fun p => collapse fun j => unc (WithGeneratedByTopology.equiv p j)) (by
    rintro p q ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    change collapse (fun j => unc (WithGeneratedByTopology.equiv p j)) =
      collapse (fun j => unc (WithGeneratedByTopology.equiv q j))
    rw [collapse_of_inl j ⟨⟩ (by rw [hj]; rfl), collapse_of_inl k ⟨⟩ (by rw [hk]; rfl)])

theorem pwInv_smashOf (y : ∀ _ : Fin n, CPt G x) :
    pwInv (StableAdams.SimplicialSpaceRealization.smashOf (X := fun _ : Fin n => CPt G x) (b := fun _ => Sum.inl ()) y) =
      collapse fun j => unc (y j) := rfl

/-- `pw` of a collapsed tuple is the smash class of the coordinatewise cone points. -/
theorem pw_collapse (h : Fin n → PUnit.{u+1} ⊕ Comp G x) :
    pw (collapse h) = StableAdams.SimplicialSpaceRealization.smashOf (X := fun _ : Fin n => CPt G x)
      (b := fun _ => Sum.inl ()) fun j => cmpB (h j) := by
  rcases exists_eq_inr_or (f := h) with ⟨c, rfl⟩ | ⟨k, hk⟩
  · rw [collapse_inr]
    rfl
  · rw [collapse_of_inl k ⟨⟩ hk]
    refine (StableAdams.SimplicialSpaceRealization.smashOf_of_mem (j := k) ?_).symm
    rw [hk]
    rfl

variable (G) in
theorem pwInv_pw (z : Pow G (n + 1) x) : pwInv (pw z) = z := by
  rcases z with ⟨⟩ | f
  · exact collapse_of_inl (C := Comp G x) 0 ⟨⟩ rfl
  · change collapse (fun j => unc (cmp (f j))) = _
    simp only [unc_cmp]
    exact collapse_inr f

theorem pw_pwInv (d : DPtG G (n + 1) x) : pw (pwInv d) = d := by
  obtain ⟨y, rfl⟩ := StableAdams.SimplicialSpaceRealization.smashOf_surjective d
  rw [pwInv_smashOf]
  rcases exists_eq_inr_or (f := fun j => unc (y j)) with ⟨c, hc⟩ | ⟨k, hk⟩
  · rw [hc, collapse_inr]
    change StableAdams.SimplicialSpaceRealization.smashOf (fun j => cmp (c j)) = _
    congr 1
    funext j
    exact cmp_of_unc_eq_inr (congrFun hc j)
  · rw [collapse_of_inl k ⟨⟩ hk]
    exact (StableAdams.SimplicialSpaceRealization.smashOf_of_mem (j := k) (eq_inl_of_unc_eq_inl hk)).symm

theorem continuous_pwInv : Continuous (pwInv (G := G) (n := n) (x := x)) := by
  refine continuous_quot_lift _ ?_
  exact continuous_collapse.comp (continuous_pi fun j => continuous_unc.comp
    ((continuous_apply j).comp WithGeneratedByTopology.continuous_equiv))

variable [LocallyCompactSpace G] [T2Space G]

theorem continuous_pw : Continuous (pw (G := G) (n := n) (x := x)) := by
  have : IsGeneratedBy tests.{u} (Fin n → Comp G x) := isGeneratedBy_of_locallyCompact _
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  change Continuous fun f : Fin n → Comp G x =>
    StableAdams.SimplicialSpaceRealization.smashMk (X := fun _ : Fin n => CPt G x) (b := fun _ => Sum.inl ())
      (WithGeneratedByTopology.equiv.symm fun j => cmp (f j))
  exact StableAdams.SimplicialSpaceRealization.smashMk.continuous.comp
    (StableAdams.SimplicialSpaceRealization.continuous_kifyPi_of fun j => continuous_cmp.comp (continuous_apply j))

variable (G n x) in
/-- **The degreewise homeomorphism** `pt ⨿ (S'_x)^{n+1} ≃ₜ ⋀ⱼ C(G → pt)_x`. -/
def pwHomeo : Pow G (n + 1) x ≃ₜ DPtG G (n + 1) x where
  toFun := pw
  invFun := pwInv
  left_inv := pwInv_pw G
  right_inv := pw_pwInv
  continuous_toFun := continuous_pw
  continuous_invFun := continuous_pwInv

end Degree

/-! ### Compatibility with the simplicial operators and the isomorphism -/

section Iso

variable (G : Type u) [TopologicalSpace G] (n : ℕ)

theorem pw_powMap {x y : SimplexCategory} (θ : y ⟶ x) (z : Pow G (n + 1) x) :
    pw (powMap (n + 1) θ z) = StableAdams.SimplicialSpaceRealization.dMap (ptFam G (n + 1)) θ (pw z) := by
  rcases z with ⟨⟩ | f
  · rfl
  · change pw (collapse fun k => compMap θ (f k)) = _
    rw [pw_collapse]
    change _ = StableAdams.SimplicialSpaceRealization.smashOf fun j =>
      StableAdams.SimplicialSpaceRealization.coneMapFun (toPt G) θ (cmp (f j))
    congr 1
    funext j
    exact (coneMapFun_cmp θ (f j)).symm

variable [LocallyCompactSpace G] [T2Space G]

/-- **The point-space sphere model is the degreewise cone smash**:
`sphereModel (n + 1) G ≅ ⋀_{j ≤ n} C(G → pt)` as simplicial topological spaces. -/
def coneIso : (sphereModel (n + 1)).obj (TopCat.of G) ≅
    StableAdams.SimplicialSpaceRealization.coneSmash (ptFam G (n + 1)) :=
  NatIso.ofComponents (fun x => TopCat.isoOfHomeo (pwHomeo G n x.unop)) fun {x y} θ => by
    ext z
    exact pw_powMap G n θ.unop z

theorem coneIso_hom_app (x : SimplexCategory) (z : Pow G (n + 1) x) :
    (coneIso G n).hom.app (op x) z = pw z := rfl

end Iso

end StableAdams.ArithmeticFractureSquare.SphereReal

end
