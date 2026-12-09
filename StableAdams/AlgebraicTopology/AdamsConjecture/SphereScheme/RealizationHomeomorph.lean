module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModelConeSmash
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.BlockConcatenation
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.Homeomorph
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization homeomorphism `|𝒮^{n+1}(G)| ≃ₜ X_{n+1}(G)`

* `mconeHomeo G : M(G → pt) ≃ₜ S_G`: the based mapping cone of `G → pt` is the unreduced
  suspension `S_G` (cone tip `↦ v₋`, the point `↦ v₊`,
  `(g, τ) ↦ [g, τ]`), identity on representatives;
* `smashBridge G n : ⋀ⱼ M(G → pt) ≃ₜ S_G^{∧ n}`: the `k`-product smash `KSmash` of the
  realization library is the CGWH smash `Smash` of the suspension smash model (both are the
  quotient of the `k`-ified product by the fat wedge);
* **`realHomeo G n : Q(sphereModel (n + 1) G) ≃ₜ X_{n+1}(G)`** for a locally compact Hausdorff
  group `G`: the composite of `Q(coneIso)`, the finite interval-cone smash realization
  `StableAdams.SimplicialSpaceRealization.smashHomeo` (forward map: all suspension coordinates
  `t_j = ∑_{a_j(r)=1} u_r` at once; inverse: staircase subdivision, finite closed pasting over the
  ordering regions, and the finite `k`-product quotient test), and `smashBridge`;
* **`realHomeo_mk`**: the explicit formula on a generator `(s, z, u)`: the basepoint summand goes
  to the basepoint, and otherwise coordinate `j` goes to `v₊` (label `a_j = 1`) or to
  `[g_j, ∑_{a_j(r) = 1} u_r]` (mixed label `a_j` with group label `g_j`).
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.ArithmeticFractureSquare.SuspensionSmash unitInterval

universe u

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.SphereReal

/-! ### The mapping cone of `G → pt` is the suspension -/

section MCone

variable (G : Type u) [TopologicalSpace G] [One G]

/-- `M(G → pt) → S_G`. -/
def mconeToSusp : C(StableAdams.SimplicialSpaceRealization.MCone (toPt G), Susp G) where
  toFun := Quot.lift (Sum.elim (fun _ => vMinus G) (Sum.elim (fun _ => vPlus G) (Susp.mk G)))
    (by
      intro p q h
      cases h with
      | zero x => exact Susp.mk_zero x
      | one x => exact Susp.mk_one x)
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_const,
    continuous_sum_dom.2 ⟨continuous_const, Susp.continuous_mk G⟩⟩)

/-- `S_G → M(G → pt)`. -/
def suspToMcone : C(Susp G, StableAdams.SimplicialSpaceRealization.MCone (toPt G)) where
  toFun := Quotient.lift (s := suspSetoid G) (fun x => StableAdams.SimplicialSpaceRealization.mcU x.1 x.2) (by
    rintro ⟨g, t⟩ ⟨g', t'⟩ (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h]
    · simp only at h1 h2
      subst h1 h2
      rw [StableAdams.SimplicialSpaceRealization.mcU_zero, StableAdams.SimplicialSpaceRealization.mcU_zero]
    · simp only at h1 h2
      subst h1 h2
      rw [StableAdams.SimplicialSpaceRealization.mcU_one, StableAdams.SimplicialSpaceRealization.mcU_one])
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact StableAdams.SimplicialSpaceRealization.mcMk.continuous.comp (continuous_inr.comp continuous_inr)

/-- **The mapping cone of `G → pt` is the unreduced suspension** `S_G`. -/
def mconeHomeo : StableAdams.SimplicialSpaceRealization.MCone (toPt G) ≃ₜ Susp G where
  toFun := mconeToSusp G
  invFun := suspToMcone G
  left_inv p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with ⟨⟩ | ⟨⟨⟩⟩ | ⟨x, τ⟩
      · exact StableAdams.SimplicialSpaceRealization.mcU_zero (1 : G)
      · exact StableAdams.SimplicialSpaceRealization.mcU_one (1 : G)
      · rfl
  right_inv y := by
    induction y using Quotient.inductionOn with
    | h x => rfl
  continuous_toFun := (mconeToSusp G).continuous
  continuous_invFun := (suspToMcone G).continuous

@[simp] theorem mconeHomeo_base :
    mconeHomeo G (StableAdams.SimplicialSpaceRealization.mcBase (f := toPt G)) = vMinus G := rfl

@[simp] theorem mconeHomeo_mcA (a : PUnit.{u+1}) :
    mconeHomeo G (StableAdams.SimplicialSpaceRealization.mcA (f := toPt G) a) = vPlus G := rfl

@[simp] theorem mconeHomeo_mcU (g : G) (τ : I) :
    mconeHomeo G (StableAdams.SimplicialSpaceRealization.mcU (f := toPt G) g τ) = Susp.mk G (g, τ) := rfl

theorem mconeHomeo_symm_vMinus : (mconeHomeo G).symm (vMinus G) = StableAdams.SimplicialSpaceRealization.mcBase := by
  rw [← mconeHomeo_base G, Homeomorph.symm_apply_apply]

end MCone

/-! ### The two finite smash products agree -/

section Smash

variable (G : Type u) [TopologicalSpace G] [One G] (n : ℕ)

/-- The realization library's `k`-product smash of the mapping cones. -/
abbrev MSm : Type u := StableAdams.SimplicialSpaceRealization.MSmash (ptFam G n)

instance : IsGeneratedBy tests.{u} (KPi (Susp G) n) := isGeneratedBy_of_uCompactlyGeneratedSpace _

/-- `⋀ⱼ M(G → pt) → S_G^{∧ n}`. -/
def bridgeFun : MSm G n → Smash (Susp G) (vMinus G) n :=
  Quot.lift (fun p => Smash.mk _ _ n (KPi.ofPi _ n fun j =>
      mconeHomeo G (WithGeneratedByTopology.equiv p j))) (by
    rintro p q ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    refine Smash.mk_eq_mk_iff.2 (Or.inr ⟨⟨j, ?_⟩, ⟨k, ?_⟩⟩)
    · change mconeHomeo G (WithGeneratedByTopology.equiv p j) = vMinus G
      rw [hj]; rfl
    · change mconeHomeo G (WithGeneratedByTopology.equiv q k) = vMinus G
      rw [hk]; rfl)

/-- `S_G^{∧ n} → ⋀ⱼ M(G → pt)`. -/
def bridgeInv : Smash (Susp G) (vMinus G) n → MSm G n :=
  Quotient.lift (s := smashSetoid (Susp G) (vMinus G) n)
    (fun x => StableAdams.SimplicialSpaceRealization.smashOf (X := fun _ : Fin n => StableAdams.SimplicialSpaceRealization.MCone (toPt G))
      (b := fun _ => StableAdams.SimplicialSpaceRealization.mcBase) fun j => (mconeHomeo G).symm (KPi.toPi _ n x j)) (by
    rintro x z (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · rfl
    · refine (StableAdams.SimplicialSpaceRealization.smashOf_of_mem (j := i) ?_).trans
        (StableAdams.SimplicialSpaceRealization.smashOf_of_mem (j := j) ?_).symm
      · change (mconeHomeo G).symm (x i) = _
        rw [hi, mconeHomeo_symm_vMinus]
      · change (mconeHomeo G).symm (z j) = _
        rw [hj, mconeHomeo_symm_vMinus])

theorem continuous_bridgeFun : Continuous (bridgeFun G n) := by
  refine continuous_quot_lift _ ((Smash.continuous_mk _ _ n).comp ?_)
  refine (KPi.continuous_iff (Susp G) n _).2 ?_
  exact continuous_pi fun j => (mconeHomeo G).continuous.comp
    (StableAdams.SimplicialSpaceRealization.continuous_kifyPi_apply j)

theorem continuous_bridgeInv : Continuous (bridgeInv G n) := by
  refine Continuous.quotient_lift ?_ _
  exact StableAdams.SimplicialSpaceRealization.smashMk.continuous.comp (continuous_symm_comp (continuous_pi fun j =>
    (mconeHomeo G).symm.continuous.comp ((continuous_apply j).comp (KPi.continuous_toPi _ n))))

/-- **The realization library's smash is the suspension smash model**:
`⋀ⱼ M(G → pt) ≃ₜ S_G^{∧ n}`. -/
def smashBridge : MSm G n ≃ₜ Smash (Susp G) (vMinus G) n where
  toFun := bridgeFun G n
  invFun := bridgeInv G n
  left_inv p := by
    induction p using Quot.ind with
    | mk p =>
      change StableAdams.SimplicialSpaceRealization.smashMk (WithGeneratedByTopology.equiv.symm fun j =>
        (mconeHomeo G).symm (mconeHomeo G (WithGeneratedByTopology.equiv p j))) =
          StableAdams.SimplicialSpaceRealization.smashMk p
      simp only [Homeomorph.symm_apply_apply]
      rfl
  right_inv y := by
    induction y using Quotient.inductionOn with
    | h x =>
      change Smash.mk _ _ n (KPi.ofPi _ n fun j => mconeHomeo G
        ((mconeHomeo G).symm (KPi.toPi _ n x j))) = Smash.mk _ _ n x
      simp only [Homeomorph.apply_symm_apply]
      rfl
  continuous_toFun := continuous_bridgeFun G n
  continuous_invFun := continuous_bridgeInv G n

theorem smashBridge_smashOf (y : Fin n → StableAdams.SimplicialSpaceRealization.MCone (toPt G)) :
    smashBridge G n (StableAdams.SimplicialSpaceRealization.smashOf y) =
      Smash.mk _ _ n (KPi.ofPi _ n fun j => mconeHomeo G (y j)) := rfl

end Smash

/-! ### The realization homeomorphism -/

section Real

variable (G : Type u) [TopologicalSpace G] [Group G] [LocallyCompactSpace G] [T2Space G] (n : ℕ)

/-- `|𝒮^{n+1}(G)|`: the realization `Q` of the point-space model. -/
abbrev SphReal : Type u := StableAdams.SimplicialSpaceRealization.Q ((sphereModel (n + 1)).obj (TopCat.of G))

/-- **The realization homeomorphism** `|𝒮^{n+1}(G)| ≃ₜ X_{n+1}(G)`, for a locally compact
Hausdorff group `G`. -/
def realHomeo : SphReal G n ≃ₜ X G (n + 1) :=
  haveI : IsGeneratedBy tests.{u} G := isGeneratedBy_of_locallyCompact G
  haveI : IsGeneratedBy tests.{u} PUnit.{u+1} := isGeneratedBy_of_locallyCompact _
  (StableAdams.SimplicialSpaceRealization.qIso (coneIso G n)).trans
    ((StableAdams.SimplicialSpaceRealization.smashHomeo (ptFam G (n + 1))).trans (smashBridge G (n + 1)))

end Real

/-! ### Coordinates of generators -/

section Coord

variable {G : Type u} [TopologicalSpace G] [One G]


/-- The suspension coordinate of one coordinate of a generator: `v₊` for the label `a = 1`, and
`[g, ∑_{a(r)=1} u_r]` for a mixed label `a` with group label `g`. -/
def suspCoord {x : SimplexCategory} (c : Comp G x) (t : StableAdams.SimplicialSpaceRealization.Δ.{u} x) : Susp G :=
  Sum.elim (fun _ => vPlus G) (fun p => Susp.mk G (p.2, StableAdams.SimplicialSpaceRealization.tau p.1.a t)) c

@[simp] theorem suspCoord_inl {x : SimplexCategory} (p : PUnit.{u+1}) (t : StableAdams.SimplicialSpaceRealization.Δ.{u} x) :
    suspCoord (.inl p : Comp G x) t = vPlus G := rfl

@[simp] theorem suspCoord_inr {x : SimplexCategory} (m : Mixed x) (g : G)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{u} x) :
    suspCoord (.inr (m, g) : Comp G x) t = Susp.mk G (g, StableAdams.SimplicialSpaceRealization.tau m.a t) := rfl

end Coord

section CoordX

variable (G : Type u) [TopologicalSpace G] [Group G] (n : ℕ)

/-- The value of the realization on a generator `(x, z, t)`. -/
def realCoord {x : SimplexCategory} (z : Pow G (n + 1) x) (t : StableAdams.SimplicialSpaceRealization.Δ.{u} x) :
    X G (n + 1) :=
  Sum.elim (fun _ => X.base G (n + 1))
    (fun f => Smash.mk _ _ (n + 1) (KPi.ofPi _ (n + 1) fun j => suspCoord (f j) t)) z

variable {G} in
theorem mconeHomeo_fwdFun_cmp {x : SimplexCategory} (c : Comp G x) (t : StableAdams.SimplicialSpaceRealization.Δ.{u} x) :
    mconeHomeo G (StableAdams.SimplicialSpaceRealization.fwdFun (toPt G) x (cmp c, t)) = suspCoord c t := by
  rcases c with ⟨⟩ | ⟨m, g⟩ <;> rfl

end CoordX

section Real2

variable {G : Type u} [TopologicalSpace G] [Group G] [LocallyCompactSpace G] [T2Space G] (n : ℕ)

/-- **The formula**: on a generator, the realization homeomorphism is given by the suspension
coordinates `t_j = ∑_{a_j(r)=1} u_r`. -/
theorem realHomeo_mk (x : SimplexCategory) (z : ((sphereModel (n + 1)).obj (TopCat.of G)).obj (op x))
    (t : StableAdams.SimplicialSpaceRealization.Δ.{u} x) :
    realHomeo G n (StableAdams.SimplicialSpaceRealization.mk x z t) =
      realCoord G n z t := by
  rcases z with ⟨⟩ | f
  · rfl
  · change Smash.mk _ _ (n + 1) (KPi.ofPi _ (n + 1) fun j =>
      mconeHomeo G (StableAdams.SimplicialSpaceRealization.fwdFun (toPt G) x (cmp (f j), t))) = _
    simp only [mconeHomeo_fwdFun_cmp]
    rfl

end Real2

end StableAdams.ArithmeticFractureSquare.SphereReal

end
