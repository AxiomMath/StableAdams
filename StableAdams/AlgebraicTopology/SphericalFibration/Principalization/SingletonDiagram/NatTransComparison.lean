module

public import Mathlib.Tactic.Monotonicity.Lemmas
public import StableAdams.Topology.Category.CGWH.MappingSpace.Composition
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.LowDegreeValue
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuples
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison `ρ : Nat_k(F, E) → Nat_k(F, K)` and low-degree identities

* `rhoSet p = (r_S ∘ p_S)_S`, natural since `r` is; **`rhoK`**, continuous.
* `rSet_lowVal`, `lowVal_self`: in degree `≤ 1`, `r_S` and `lowVal S` are mutually inverse;
  `rSet_injective`; `lowVal_natural`: `lowVal` is natural in rigid maps between degree-`≤ 1` objects.
* `del S j = S \ {j}` (`deg_del`, `del_subset`); `Fmap_retr_incl_of_coord`: a point with `xⱼ = *`
  is in the image of `F(S \ {j})`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

variable (E) in
/-- `r_S` as a compact-test map. -/
def rHom (S : Rig n) : Hom.{u} (E.obj S) (Kobj E S) := ⟨rmap E S, (rmap E S).continuous.continuousGeneratedBy⟩

/-- **`ρ p = r ∘ p`.** -/
def rhoSet (p : NatSet Yf E) : NatSet Yf (Kfun E) :=
  ⟨fun S => (homComp (p.1 S) (rHom E S) : Hom.{u} (Fobj Yf S) (Kobj E S)), fun S T f x => by
    show (Kfun E).map f (rmap E S (p.1 S x)) = rmap E T (p.1 T (Fmap Yf f x))
    rw [← p.2 f x]
    exact (ConcreteCategory.congr_hom ((rfun E).naturality f) (p.1 S x)).symm⟩

@[simp] theorem rhoSet_apply (p : NatSet Yf E) (S : Rig n) (x : Fobj Yf S) :
    (rhoSet p).1 S x = rmap E S (p.1 S x) := rfl

variable (Yf E) in
/-- **`ρ : Nat_k(F, E) → Nat_k(F, K)`**, continuous. -/
def rhoK : C(NE Yf E, NE Yf (Kfun E)) :=
  ⟨fun q => WithGeneratedByTopology.equiv.symm (rhoSet (nat q)),
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (Continuous.subtype_mk (continuous_pi fun S =>
      (WithGeneratedByTopology.continuous_equiv.comp (expEquiv ((rmap E S).comp (evE Yf E S))).continuous).congr
        fun q => rfl) _)⟩

theorem nat_rhoK (q : NE Yf E) : nat (rhoK Yf E q) = rhoSet (nat q) := rfl

/-! ### Low degrees -/

theorem deg_pos_of_crd {S : Rig n} (j : Crd S) : 1 ≤ RigidSubset.deg S := by
  unfold RigidSubset.deg
  exact Finset.card_pos.2 ⟨j.1.succ, Finset.mem_erase.2 ⟨Fin.succ_ne_zero _, j.2⟩⟩

theorem crd_eq_oneCoord {S : Rig n} (h : RigidSubset.deg S = 1) (j : Crd S) :
    j = oneCoord (subset_refl S.carrier) h := by
  have hj : j.1.succ ∈ (sing (oneCoord (subset_refl S.carrier) h).1).carrier := by
    rw [sing_oneCoord]; exact j.2
  exact Subtype.ext (crd_sing_eq ⟨j.1, hj⟩)

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem map_incl_retrS {S : Rig n} (z : KSet E S) (c j : Crd S) (hcj : c = j)
    (h' : (sing c.1).carrier ⊆ S.carrier) :
    E.map (RigidSubset.incl h' ≫ retrS S j) (z.1.2 c) = z.1.2 j := by
  subst hcj
  rw [show (RigidSubset.incl h' ≫ retrS S c : sing c.1 ⟶ sing c.1) = 𝟙 _ from
    RigidSubset.hom_ext (by
      show (sing c.1).carrier ∩ (sing c.1).carrier = (sing c.1).carrier
      exact Finset.inter_self _), E.map_id]
  rfl

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
/-- In degree `≤ 1`, `r_S ∘ lowVal S = 1`. -/
theorem rSet_lowVal {S : Rig n} (hd : RigidSubset.deg S ≤ 1) (z : KSet E S) :
    rSet E S (lowVal S (subset_refl _) z) = z := by
  apply Subtype.ext; refine Prod.ext (pr_lowVal _ _ _) (funext fun j => ?_)
  have h1 : RigidSubset.deg S = 1 := le_antisymm hd (deg_pos_of_crd j)
  show E.map (retrS S j) (lowVal S _ z) = z.1.2 j
  unfold lowVal
  rw [dite_eq_left h1, ← ConcreteCategory.comp_apply, ← E.map_comp]
  exact map_incl_retrS z _ j (crd_eq_oneCoord h1 j).symm _

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
/-- In degree `≤ 1`, `lowVal S ∘ r_S = 1`. -/
theorem lowVal_self {S : Rig n} (hd : RigidSubset.deg S ≤ 1) (x : E.obj S) :
    lowVal S (subset_refl _) (rSet E S x) = x := by
  rw [lowVal_rSet _ hd, retr_self, E.map_id]; rfl

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem rSet_injective {S : Rig n} (hd : RigidSubset.deg S ≤ 1) {x y : E.obj S}
    (h : rSet E S x = rSet E S y) : x = y := by
  rw [← lowVal_self hd x, h, lowVal_self hd y]

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
/-- **`lowVal` is natural** between objects of degree `≤ 1`. -/
theorem lowVal_natural {S T : Rig n} (hS : RigidSubset.deg S ≤ 1) (hT : RigidSubset.deg T ≤ 1)
    (f : S ⟶ T) (z : KSet E S) :
    E.map f (lowVal S (subset_refl _) z) = lowVal T (subset_refl _) (KmapSet f z) := by
  apply rSet_injective hT
  rw [← rSet_natural, rSet_lowVal hS, rSet_lowVal hT]

/-! ### Deleting a coordinate -/

/-- `S \ {j}`. -/
def del (S : Rig n) (j : Crd S) : Rig n :=
  ⟨S.carrier.erase j.1.succ, Finset.mem_erase.2 ⟨(Fin.succ_ne_zero _).symm, S.base_mem⟩⟩

theorem del_subset (S : Rig n) (j : Crd S) : (del S j).carrier ⊆ S.carrier := Finset.erase_subset _ _

theorem deg_del (S : Rig n) (j : Crd S) : RigidSubset.deg (del S j) + 1 = RigidSubset.deg S := by
  unfold RigidSubset.deg del
  simp only
  rw [Finset.erase_right_comm, Finset.card_erase_add_one
    (Finset.mem_erase.2 ⟨Fin.succ_ne_zero _, j.2⟩)]

variable (Yf) in
/-- A point with `j`-th coordinate the basepoint is in the image of `F(S \ {j})`. -/
theorem Fmap_retr_incl_of_coord {S : Rig n} (j : Crd S) (x : Fobj Yf S)
    (hx : coord Yf x j = Yf.y₀ j.1) :
    Fmap Yf (RigidSubset.incl (del_subset S j)) (Fmap Yf (RigidSubset.retr (del_subset S j)) x) = x := by
  funext c
  show coord Yf (Fmap Yf _ (Fmap Yf _ x)) c = coord Yf x c
  rw [coord_Fmap]
  split_ifs with h
  · rw [coord_Fmap, dite_eq_left (show _ ∈ (RigidSubset.retr (del_subset S j)).supp from h)]
  · have : c = j := by
      apply Subtype.ext
      by_contra hne
      exact h (Finset.mem_erase.2 ⟨fun h' => hne (Fin.succ_inj.1 h'), c.2⟩)
    subst this; exact hx.symm

end StableAdams.ConnectiveComplexKTheory.Principalization
