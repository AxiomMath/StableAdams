module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Nat_k(F, K)` as pointed singleton tuples over a moving base point

* `ins i : Yᵢ → F({0, i})`, the singleton insertion; `Fmap_retrS`: `F(S ⟶ {0, j}) x = ins j xⱼ`.
* `TupSet ⊆ B × ∏ᵢ Hom(Yᵢ, Eᵢ)`: `(b, (fᵢ))` with `pᵢ fᵢ ≡ b` and `fᵢ(*) = sᵢ(b)`; `Tup = k(TupSet)`.
* `toTup`, `p ↦ (p_{0}(*), (y ↦ p_{0,i}(ins y)ᵢ)ᵢ)`, and `ofTup`,
  `(b, f) ↦ (x ↦ (b, (f_j(x_j))_j))_S`, are mutually inverse bijections between
  `NatSet Yf (Kfun E)` and `TupSet` (`toTup_ofTup`, `ofTup_toTup`).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} (Yf : CWFactors.{u} n) (E : Rig n ⥤ TopCat.{u})

theorem crd_sing_eq {i : Fin n} (j : Crd (sing i)) : j.1 = i := by
  have h := j.2
  simp only [sing, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact (Fin.succ_ne_zero _ h).elim
  · exact Fin.succ_inj.1 h

/-- The coordinate of `{0, i}`. -/
def ci (i : Fin n) : Crd (sing i) := ⟨i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- **The singleton insertion** `Yᵢ → F({0, i})`. -/
def ins (i : Fin n) (y : Yf.Y i) : Fobj Yf (sing i) := fun j =>
  if h : j.1 = i then cast (congrArg Yf.Y h.symm) y else Yf.y₀ j.1

theorem coord_ins_ci (i : Fin n) (y : Yf.Y i) : coord Yf (ins Yf i y) (ci i) = y := by
  show (if h : i = i then cast (congrArg Yf.Y h.symm) y else Yf.y₀ i) = y
  rw [dite_eq_left rfl, cast_eq]

theorem continuous_ins (i : Fin n) : Continuous (ins Yf i) := by
  refine continuous_toF Yf _ fun j => ?_
  obtain ⟨c, hc⟩ := j
  obtain rfl : c = i := crd_sing_eq ⟨c, hc⟩
  show Continuous fun y => (if h : c = c then cast (congrArg Yf.Y h.symm) y else Yf.y₀ c)
  simp only [dite_eq_left rfl, cast_eq]
  exact continuous_id

theorem ins_y₀ (i : Fin n) : ins Yf i (Yf.y₀ i) = ptF Yf (sing i) := by
  funext j
  obtain ⟨c, hc⟩ := j
  obtain rfl : c = i := crd_sing_eq ⟨c, hc⟩
  show (if h : c = c then cast (congrArg Yf.Y h.symm) (Yf.y₀ c) else Yf.y₀ c) = Yf.y₀ c
  rw [dite_eq_left rfl, cast_eq]

theorem Fmap_retrS {S : Rig n} (j : Crd S) (x : Fobj Yf S) :
    Fmap Yf (retrS S j) x = ins Yf j.1 (coord Yf x j) := by
  funext c
  obtain ⟨c1, hc⟩ := c
  obtain rfl : c1 = j.1 := crd_sing_eq ⟨c1, hc⟩
  show (if h : j.1.succ ∈ (retrS S j).supp then coord Yf x ⟨j.1, (retrS S j).le_src h⟩
      else Yf.y₀ j.1) =
    (if h : j.1 = j.1 then cast (congrArg Yf.Y h.symm) (coord Yf x j) else Yf.y₀ j.1)
  rw [dite_eq_left (show j.1.succ ∈ (retrS S j).supp from hc), dite_eq_left rfl, cast_eq]

/-- **The pointed singleton tuples over a common moving base point.** -/
def TupSet : Set (Bse E × ∀ i, Hom.{u} (Yf.Y i) (E.obj (sing i))) :=
  {z | (∀ i y, pr E (sing i) (z.2 i y) = z.1) ∧ ∀ i, z.2 i (Yf.y₀ i) = sec E (sing i) z.1}

/-- `Tup = k(TupSet)`. -/
abbrev Tup : Type u := kify.{u} (TupSet Yf E)

variable {Yf E}

/-- The selected point of a transformation into `K`. -/
def bK (q : NatSet Yf (Kfun E)) : Bse E := (kt (q.1 (zero n) (ptF Yf (zero n)))).1.1

theorem kt_base (q : NatSet Yf (Kfun E)) (S : Rig n) (x : Fobj Yf S) :
    (kt (q.1 S x)).1.1 = bK q := by
  have h := q.2 (retr0 S) x
  have h2 : Fmap Yf (retr0 S) x = ptF Yf (zero n) := Subsingleton.elim _ _
  rw [h2] at h
  have := congrArg (fun z : Kobj E (zero n) => (kt z).1.1) h
  exact this

theorem kt_ptF (q : NatSet Yf (Kfun E)) (S : Rig n) (j : Crd S) :
    (kt (q.1 S (ptF Yf S))).1.2 j = sec E (sing j.1) (bK q) := by
  have h := q.2 (incl0 S) (ptF Yf (zero n))
  rw [Fmap_ptF] at h
  have hnot : j.1.succ ∉ (incl0 S).supp := by
    intro hj
    simp only [incl0, RigidSubset.incl, zero, Finset.mem_singleton] at hj
    exact Fin.succ_ne_zero _ hj
  rw [← h]
  show (KmapSet (E := E) (incl0 S) (kt (q.1 (zero n) (ptF Yf (zero n))))).1.2 j = _
  unfold KmapSet
  dsimp only
  rw [dite_eq_right hnot]
  rfl

/-- The `i`-th singleton map `y ↦ p_{0,i}(ins y)ᵢ`. -/
def fSing (q : NatSet Yf (Kfun E)) (i : Fin n) : Hom.{u} (Yf.Y i) (E.obj (sing i)) :=
  ⟨fun y => (kt (q.1 (sing i) (ins Yf i y))).1.2 (ci i),
    (((continuous_apply (ci i)).comp (continuous_snd.comp (continuous_subtype_val.comp
      WithGeneratedByTopology.continuous_equiv))).comp
      ((toCM (q.1 (sing i))).continuous.comp (continuous_ins Yf i))).continuousGeneratedBy⟩

/-- `p ↦ (b, (fᵢ))`. -/
def toTup (q : NatSet Yf (Kfun E)) : TupSet Yf E :=
  ⟨(bK q, fSing q), fun i y => ((kt (q.1 (sing i) (ins Yf i y))).2 (ci i)).trans (kt_base q _ _),
    fun i => by
      show (kt (q.1 (sing i) (ins Yf i (Yf.y₀ i)))).1.2 (ci i) = _
      rw [ins_y₀]; exact kt_ptF q _ _⟩

/-- `(b, (fᵢ)) ↦ (x ↦ (b, (f_j(x_j))_j))`. -/
def ofTupSet (z : TupSet Yf E) (S : Rig n) (x : Fobj Yf S) : KSet E S :=
  ⟨(z.1.1, fun j => z.1.2 j.1 (coord Yf x j)), fun j => z.2.1 _ _⟩

theorem continuous_ofTupSet (z : TupSet Yf E) (S : Rig n) : Continuous (ofTupSet z S) :=
  Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun j =>
    (toCM (z.1.2 j.1)).continuous.comp (continuous_coord Yf j))) _

theorem KmapSet_ofTupSet (z : TupSet Yf E) {S T : Rig n} (f : S ⟶ T) (x : Fobj Yf S) :
    KmapSet f (ofTupSet z S x) = ofTupSet z T (Fmap Yf f x) := by
  apply Subtype.ext; refine Prod.ext rfl (funext fun j => ?_)
  show (if h : j.1.succ ∈ f.supp then z.1.2 j.1 (coord Yf x ⟨j.1, f.le_src h⟩) else sec E _ z.1.1) =
    z.1.2 j.1 (coord Yf (Fmap Yf f x) j)
  rw [coord_Fmap]
  split_ifs
  · rfl
  · exact (z.2.2 j.1).symm

/-- The inverse family. -/
def ofTup (z : TupSet Yf E) : NatSet Yf (Kfun E) :=
  ⟨fun S => (⟨WithGeneratedByTopology.equiv.symm ∘ ofTupSet z S,
    (StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (continuous_ofTupSet z S)).continuousGeneratedBy⟩ :
      Hom.{u} (Fobj Yf S) (Kobj E S)),
    fun S T f x => congrArg (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E T)).symm
      (KmapSet_ofTupSet z f x)⟩

theorem toTup_ofTup (z : TupSet Yf E) : toTup (ofTup z) = z := by
  apply Subtype.ext; refine Prod.ext rfl (funext fun i => ContinuousMapGeneratedBy.ext (funext fun y => ?_))
  show z.1.2 i (coord Yf (ins Yf i y) (ci i)) = z.1.2 i y
  rw [coord_ins_ci]

theorem ofTup_toTup (q : NatSet Yf (Kfun E)) : ofTup (toTup q) = q := by
  apply Subtype.ext; funext S; apply ContinuousMapGeneratedBy.ext; funext x
  apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E S)).injective
  apply Subtype.ext; refine Prod.ext (kt_base q S x).symm (funext fun j => ?_)
  show (kt (q.1 (sing j.1) (ins Yf j.1 (coord Yf x j)))).1.2 (ci j.1) = (kt (q.1 S x)).1.2 j
  rw [← Fmap_retrS, ← q.2 (retrS S j) x]
  show (KmapSet (E := E) (retrS S j) (kt (q.1 S x))).1.2 (ci j.1) = _
  unfold KmapSet
  dsimp only
  rw [dite_eq_left (show (ci j.1).1.succ ∈ (retrS S j).supp from
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
  rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
