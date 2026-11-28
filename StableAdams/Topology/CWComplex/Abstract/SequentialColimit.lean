module

public import StableAdams.Topology.CWComplex.Attachment.SequentialColimit
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# `ℕ`-indexed colimits in `TopCat` are ordinary sequential colimits

For a functor `F : ℕ ⥤ TopCat.{u}` and a colimit cocone `(Y, ι)`, the apex `Y` is homeomorphic,
compatibly with the stage maps, to the concrete sequential colimit `Colim` of the successor maps
`F.obj n ⟶ F.obj (n + 1)`. No separation axiom is assumed.
-/

open CategoryTheory Limits Topology
open StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

section Bridge

variable (F : ℕ ⥤ TopCat.{u})

/-- The successor map `F n → F (n + 1)`. -/
def stepMap (n : ℕ) : C(F.obj n, F.obj (n + 1)) := (F.map (homOfLE (Nat.le_succ n))).hom

theorem map_eq_emb {m n : ℕ} (h : m ≤ n) (z : F.obj m) :
    F.map (homOfLE h) z = emb (stepMap F) h z := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [emb_self, show homOfLE (le_refl m) = 𝟙 m from Subsingleton.elim _ _, F.map_id]
    rfl
  | succ n hmn ih =>
    rw [emb_succ (stepMap F) hmn, ← ih,
      show homOfLE (Nat.le_succ_of_le hmn) = homOfLE hmn ≫ homOfLE (Nat.le_succ n) from rfl,
      F.map_comp]
    rfl

theorem map_eq_emb' {m n : ℕ} (g : m ⟶ n) (z : F.obj m) :
    F.map g z = emb (stepMap F) (leOfHom g) z := by
  rw [← map_eq_emb]
  rfl

variable {F} {Y : TopCat.{u}} {ι : F ⟶ (Functor.const ℕ).obj Y} (hc : IsColimit (Cocone.mk Y ι))

theorem cocone_succ (n : ℕ) (z : F.obj n) : ι.app (n + 1) (stepMap F n z) = ι.app n z := by
  have h := ι.naturality (homOfLE (Nat.le_succ n))
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h
  exact ConcreteCategory.congr_hom h z

/-- The map `Colim → Y`. -/
def colimToApex : C(Colim (stepMap F), Y) :=
  colimDesc (stepMap F) (fun n => (ι.app n).hom) (fun n z => cocone_succ n z)

/-- The cocone on `F` with apex the concrete colimit. -/
def concreteCocone : Cocone F where
  pt := TopCat.of (Colim (stepMap F))
  ι :=
    { app := fun n => TopCat.ofHom (stage (stepMap F) n)
      naturality := by
        intro m n g
        ext z
        change stage (stepMap F) n (F.map g z) = stage (stepMap F) m z
        rw [map_eq_emb', stage_emb] }

/-- The map `Y → Colim`, from the universal property of `Y`. -/
def apexToColim : Y ⟶ TopCat.of (Colim (stepMap F)) := hc.desc (concreteCocone (F := F))

theorem apexToColim_app (n : ℕ) (z : F.obj n) :
    apexToColim hc (ι.app n z) = stage (stepMap F) n z := by
  have := ConcreteCategory.congr_hom (hc.fac (concreteCocone (F := F)) n) z
  exact this

/-- **The apex is the concrete sequential colimit.** -/
def colimHomeo : Colim (stepMap F) ≃ₜ Y where
  toFun := colimToApex (ι := ι)
  invFun := apexToColim hc
  left_inv p := by
    obtain ⟨n, z, rfl⟩ := stage_surjective (stepMap F) p
    exact apexToColim_app hc n z
  right_inv y := by
    have h : apexToColim hc ≫ TopCat.ofHom (colimToApex (ι := ι)) = 𝟙 Y := by
      refine hc.hom_ext fun n => ?_
      ext z
      change colimToApex (apexToColim hc (ι.app n z)) = ι.app n z
      rw [apexToColim_app]
      rfl
    exact ConcreteCategory.congr_hom h y
  continuous_toFun := (colimToApex (ι := ι)).continuous
  continuous_invFun := (apexToColim hc).hom.continuous

theorem colimHomeo_stage (n : ℕ) (z : F.obj n) :
    colimHomeo hc (stage (stepMap F) n z) = ι.app n z := rfl

end Bridge

end StableAdams.ArithmeticFractureSquare.CWCat
