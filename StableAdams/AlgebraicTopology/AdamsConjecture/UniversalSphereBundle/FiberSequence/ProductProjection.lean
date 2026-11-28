module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre of the actual rigid bundle as a product of singleton fibres

* `singMap`: `Sing` of a continuous map;
* `factorHomeo`, `fibProdHomeo` (`fibProdHomeo_apply`: its coordinates are `rigidProjX`): for an enumeration
  `s : Fin k ≃ S`, the fibre `∏_t V_t` of `E_I^S` is homeomorphic to `∏_k V_{(i_{s_k})}`, the factors outside `S` being
  points.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.SectionedFibrationClassification
  StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-- `Sing` of a continuous map. -/
abbrev singMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Untwist.singF X ⟶ Untwist.singF Y :=
  TopCat.toSSet.map (TopCat.ofHom f)

/-! ### The fibres factor along the singleton projections -/

section Clause2

variable {n : ℕ} {I : Fin n → ℕ} (S : Finset (Fin n))

theorem mem_sphSet_true (i : ℕ) {b : Bool} (hb : b = true) (y : SphT i) : y ∈ sphSet i b := by
  subst hb
  exact Set.mem_univ _

/-- A factor `V_t` (`t ∈ S`) is the fibre `V_{(i_t)}` of the singleton model. -/
def factorHomeo (t : Fin n) (ht : t ∈ S) :
    (rigidFam n I S).X t ≃ₜ FibX 1 (singI (I := I) t) Finset.univ where
  toFun x := fun u => ⟨x.1, mem_sphSet_true _ (decide_eq_true (Finset.mem_univ u)) _⟩
  invFun y := ⟨(y 0).1, mem_sphSet_true _ (decide_eq_true ht) _⟩
  left_inv _ := rfl
  right_inv y := funext fun u => by
    obtain rfl : u = 0 := Subsingleton.elim _ _
    rfl
  continuous_toFun := continuous_pi fun _ => continuous_subtype_val.subtype_mk _
  continuous_invFun := ((continuous_apply 0).subtype_val).subtype_mk _

instance (S : Finset (Fin n)) : Unique (∀ t : {t // ¬ t ∈ S}, (rigidFam n I S).X t) where
  default := fun t => ⟨sphBase _, sphBase_mem _ _⟩
  uniq a := funext fun t => Subtype.ext (by
    have h := (a t).2
    simp only [decide_eq_false t.2, sphSet] at h
    exact h)

/-- **The fibre of `E_I^S` is the product of the singleton fibres**, through the coordinates `s : Fin k ≃ S`. -/
def fibProdHomeo {k : ℕ} (s : Fin k ≃ {t // t ∈ S}) :
    FibX n I S ≃ₜ ∀ r : Fin k, FibX 1 (singI (I := I) (s r).1) Finset.univ :=
  (((Homeomorph.piEquivPiSubtypeProd (fun t => t ∈ S) _).trans (Homeomorph.prodUnique _ _)).trans
    (Homeomorph.piCongrLeft (Y := fun t : {t // t ∈ S} => (rigidFam n I S).X t.1) s).symm).trans
    (Homeomorph.piCongrRight fun r => factorHomeo S (s r).1 (s r).2)

theorem fibProdHomeo_apply {k : ℕ} (s : Fin k ≃ {t // t ∈ S}) (x : FibX n I S) (r : Fin k) :
    fibProdHomeo S s x r = rigidProjX S (s r).1 x := rfl

end Clause2

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
