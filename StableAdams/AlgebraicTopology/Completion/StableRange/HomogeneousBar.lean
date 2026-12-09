module

public import StableAdams.Algebra.Homology.BarComplex.Homogeneous
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.BarComplex.HomologyOfRationals
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homogeneous bar construction of `R` as a simplicial `R`-module

`BarR R` is the simplicial `R`-module `q ↦ R^{q+1} / Δ(R)`. Its underlying simplicial set is the
homogeneous bar `B R` of the additive group of `R` (`barRIso`), so for `R ≅ ℚ` its simplicial
homology vanishes above degree one (`subsingleton_barR_homology`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.SimplicialModel

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

section Ring

variable (R : Type u) [CommRing R]

/-! ### The simplicial module -/

/-- The diagonal `Δ(R) ⊆ R^k`, as an `R`-submodule. -/
def barRDiag (k : Type) : Submodule R (k → R) :=
  LinearMap.range (LinearMap.pi fun _ : k => (LinearMap.id : R →ₗ[R] R))

variable {R}

lemma mem_barRDiag {k : Type} (x : k → R) : x ∈ barRDiag R k ↔ ∃ a : R, ∀ i, x i = a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun _ => rfl⟩
  · rintro ⟨a, h⟩
    exact ⟨a, funext fun i => (h i).symm⟩

lemma barRDiag_le_comap {k l : Type} (f : k → l) :
    barRDiag R l ≤ (barRDiag R k).comap (LinearMap.funLeft R R f) := by
  intro x hx
  obtain ⟨a, ha⟩ := (mem_barRDiag x).1 hx
  exact (mem_barRDiag _).2 ⟨a, fun i => ha (f i)⟩

variable (R)

/-- **The homogeneous bar construction as a simplicial `R`-module**, `q ↦ R^{q+1} / Δ(R)`. -/
def BarR : SimplicialObject (ModuleCat.{u} R) where
  obj n := ModuleCat.of R ((Fin (n.unop.len + 1) → R) ⧸ barRDiag R (Fin (n.unop.len + 1)))
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ (LinearMap.funLeft R R f.unop.toOrderHom)
    (barRDiag_le_comap _))
  map_id _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))
  map_comp _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

variable {R}

/-- The class of a tuple. -/
abbrev barMk {q : ℕ} (x : Fin (q + 1) → R) : (BarR R) _⦋q⦌ := Submodule.Quotient.mk x

lemma barMk_surjective {q : ℕ} (z : (BarR R) _⦋q⦌) : ∃ x : Fin (q + 1) → R, barMk x = z :=
  Submodule.Quotient.mk_surjective _ z

lemma barMk_eq_zero {q : ℕ} (x : Fin (q + 1) → R) : barMk x = 0 ↔ ∃ a : R, ∀ i, x i = a := by
  change (Submodule.Quotient.mk x : (Fin (q + 1) → R) ⧸ barRDiag R (Fin (q + 1))) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_barRDiag]

lemma barR_δ {q : ℕ} (i : Fin (q + 2)) (x : Fin (q + 2) → R) :
    ((BarR R).δ i).hom (barMk x) = barMk (x ∘ i.succAbove) := rfl

/-! ### The underlying simplicial set is `B R` -/

lemma mem_barRDiag_iff_diag {k : Type} (x : k → R) : x ∈ barRDiag R k ↔ x ∈ diag R k := by
  rw [mem_barRDiag, mem_diag]

/-- The levelwise identification of the two quotients. -/
def barREquiv (n : SimplexCategoryᵒᵖ) : (UM (BarR R)).obj n ≃ (B R).obj n where
  toFun z := Quotient.liftOn' z
    (fun x => (Submodule.Quotient.mk x : (Fin (n.unop.len + 1) → R) ⧸ diag R (Fin (n.unop.len + 1))))
    fun x y h => by
      have h' : (Submodule.Quotient.mk x : (Fin (n.unop.len + 1) → R) ⧸
          barRDiag R (Fin (n.unop.len + 1))) = Submodule.Quotient.mk y := Quotient.sound' h
      exact (Submodule.Quotient.eq _).2 ((mem_barRDiag_iff_diag _).1 ((Submodule.Quotient.eq _).1 h'))
  invFun z := Quotient.liftOn' z
    (fun x => (Submodule.Quotient.mk x : (Fin (n.unop.len + 1) → R) ⧸
      barRDiag R (Fin (n.unop.len + 1))))
    fun x y h => by
      have h' : (Submodule.Quotient.mk x : (Fin (n.unop.len + 1) → R) ⧸
          diag R (Fin (n.unop.len + 1))) = Submodule.Quotient.mk y := Quotient.sound' h
      exact (Submodule.Quotient.eq _).2 ((mem_barRDiag_iff_diag _).2 ((Submodule.Quotient.eq _).1 h'))
  left_inv z := by
    induction z using Quotient.inductionOn'
    rfl
  right_inv z := by
    induction z using Quotient.inductionOn'
    rfl

variable (R) in
/-- **`U (BarR R) ≅ B R`.** -/
def barRIso : UM (BarR R) ≅ B R :=
  NatIso.ofComponents (fun n => (barREquiv n).toIso) fun {m n} f => by
    ext z
    induction z using Quotient.inductionOn'
    rfl

/-! ### Simplicial homology -/

variable (R) in
/-- The simplicial chains of `U (BarR R)` are the homogeneous bar complex `HC R R`. -/
def barRChainIso : (UM (BarR R)).chainComplex (ModuleCat.of R R) ≅ HC R R :=
  (freeChainIso R (UM (BarR R))).symm ≪≫
    (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} R)).mapIso
      (Functor.isoWhiskerRight (barRIso R) (ModuleCat.free R))

end Ring

section Field

variable {R : Type u} [Field R] [CharZero R]

/-- **`H_n(U (BarR R); R) = 0` for `n ≥ 2`** (`R ≅ ℚ`). -/
theorem subsingleton_barR_homology (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (((UM (BarR R)).chainComplex (ModuleCat.of R R)).homology n) := by
  have := subsingleton_HC_homology hR n hn
  exact ((HomologicalComplex.homologyMapIso (barRChainIso R) n).toLinearEquiv).toEquiv.subsingleton

end Field

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
