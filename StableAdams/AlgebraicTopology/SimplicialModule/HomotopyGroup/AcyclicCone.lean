module

public import StableAdams.AlgebraicTopology.Completion.StableRange.HomogeneousBarCover
public import StableAdams.CategoryTheory.Monad.SplitResolutionOfAlgebra
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.LongExactSequence
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.NormalizedHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# An acyclic simplicial module over a connected one: the loop shift

For a chain complex `C` over `ℕ` the sum of disks `P C`, `P_n = C_{n+1} × S_n` with `S_0 = 0` and
`S_n = C_n` (`n ≥ 1`), `d(b, a) = (a, 0)`, is acyclic (`subsingleton_diskC_homology`), and
`(b, a) ↦ a + d b` is a chain map `P C ⟶ C` (`diskπ`), degreewise surjective when `d₁` is
(`diskπ_surjective`).

Realizing it by Dold–Kan, a connected simplicial module `G` receives a degreewise surjection
`mooreConeMap G : mooreConeObj G ⟶ G` from a simplicial module with vanishing Moore homology
(`subsingleton_moore_mooreConeObj`); for its kernel the connecting maps are isomorphisms
`H_{j+1}(N G) ≅ H_j(N (ker))` (`cone_δ_bijective`).
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

/-! ### The sum of disks -/

section Disk

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The top part `S_n`: zero in degree `0`, everything above. -/
def diskTop (n : ℕ) : Submodule R (C.X n) := if n = 0 then ⊥ else ⊤

lemma mem_diskTop_succ (n : ℕ) (x : C.X (n + 1)) : x ∈ diskTop C (n + 1) := by
  rw [diskTop, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n))]
  exact Submodule.mem_top

lemma eq_zero_of_mem_diskTop_zero (x : C.X 0) (hx : x ∈ diskTop C 0) : x = 0 := by
  rw [diskTop, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hx
  exact (Submodule.mem_bot R).1 hx

/-- The objects `P_n = C_{n+1} × S_n`. -/
abbrev diskX (n : ℕ) : ModuleCat.{u} R := ModuleCat.of R (C.X (n + 1) × diskTop C n)

/-- The differential `(b, a) ↦ (a, 0)`. -/
def diskD (n : ℕ) : diskX C (n + 1) ⟶ diskX C n :=
  ModuleCat.ofHom (LinearMap.prod ((diskTop C (n + 1)).subtype ∘ₗ LinearMap.snd R _ _) 0)

/-- **The sum of disks.** -/
abbrev diskC : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (diskX C) (diskD C) fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

lemma diskC_d (n : ℕ) (x : (diskC C).X (n + 1)) :
    ((diskC C).d (n + 1) n).hom x = ((x.2 : C.X (n + 1)), 0) := by
  have h : (diskC C).d (n + 1) n = diskD C n := ChainComplex.of_d _ _ _
  rw [h]
  rfl

/-- **The sum of disks is acyclic.** -/
theorem subsingleton_diskC_homology (n : ℕ) : Subsingleton ((diskC C).homology n) := by
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ z : (diskC C).homology n, z = cls (diskC C) n 0 (map_zero _) by rw [h a, h b]
  intro z
  obtain ⟨x, hx, rfl⟩ := cls_surjective _ n z
  have hx2 : x.2 = 0 := by
    rcases n with _ | n
    · exact Subtype.ext (eq_zero_of_mem_diskTop_zero C _ x.2.2)
    · rw [d_next_eq_zero_iff _ (n + 1) (k := n) (by simp), diskC_d] at hx
      exact Subtype.ext (congrArg Prod.fst hx)
  refine (cls_eq_cls_iff (diskC C) n (i := n + 1) (by simp) x 0 hx _).2
    ⟨((0 : C.X (n + 2)), ⟨x.1, mem_diskTop_succ C n x.1⟩), ?_⟩
  rw [diskC_d, sub_zero]
  exact Prod.ext rfl (hx2.symm)

/-- The components of `(b, a) ↦ a + d b`. -/
def diskπf (n : ℕ) : (diskC C).X n ⟶ C.X n :=
  ModuleCat.ofHom ((diskTop C n).subtype ∘ₗ LinearMap.snd R _ _ +
    (C.d (n + 1) n).hom ∘ₗ LinearMap.fst R _ _)

lemma diskπf_apply (n : ℕ) (x : (diskC C).X n) :
    (diskπf C n).hom x = (x.2 : C.X n) + (C.d (n + 1) n).hom x.1 := rfl

/-- **The projection `P C ⟶ C`.** -/
def diskπ : diskC C ⟶ C where
  f := diskπf C
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (C.d (j + 1) j).hom ((diskπf C (j + 1)).hom x) =
      (diskπf C j).hom (((diskC C).d (j + 1) j).hom x)
    rw [diskπf_apply, diskC_d, diskπf_apply, map_add]
    have hdd := congrArg (fun φ => φ.hom x.1) (C.d_comp_d (j + 2) (j + 1) j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hdd
    rw [hdd, add_zero]
    simp

/-- `diskπ` is degreewise surjective when `d₁ : C₁ → C₀` is. -/
theorem diskπ_surjective (h0 : Function.Surjective (C.d 1 0).hom) (n : ℕ) :
    Function.Surjective ((diskπ C).f n).hom := by
  intro y
  rcases n with _ | n
  · obtain ⟨b, rfl⟩ := h0 y
    refine ⟨(b, 0), ?_⟩
    change (diskπf C 0).hom _ = _
    rw [diskπf_apply]
    simp
  · refine ⟨(0, ⟨y, mem_diskTop_succ C n y⟩), ?_⟩
    change (diskπf C (n + 1)).hom _ = _
    rw [diskπf_apply, map_zero, add_zero]

end Disk

/-! ### The simplicial realization -/

section Cone

variable {R : Type u} [Field R] (G : SimplicialObject (ModuleCat.{u} R))

/-- The Dold–Kan realization of the sum of disks on `N G`. -/
def mooreConeObj : SimplicialObject (ModuleCat.{u} R) :=
  (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).inverse.obj (diskC (moore G))

/-- `N(mooreConeObj G) ≅ P(N G)`. -/
def coneMooreIso : moore (mooreConeObj G) ≅ diskC (moore G) :=
  (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).counitIso.app _

/-- **The acyclic simplicial module over `G`.** -/
def mooreConeMap : mooreConeObj G ⟶ G := dkLift ((coneMooreIso G).hom ≫ diskπ (moore G))

/-- `mooreConeObj G` has vanishing Moore homology. -/
theorem subsingleton_moore_mooreConeObj (n : ℕ) : Subsingleton ((moore (mooreConeObj G)).homology n) := by
  have := subsingleton_diskC_homology (moore G) n
  exact ((HomologicalComplex.homologyMapIso (coneMooreIso G) n).toLinearEquiv).toEquiv.subsingleton

lemma d_one_surjective (hG : Subsingleton ((moore G).homology 0)) :
    Function.Surjective ((moore G).d 1 0).hom := by
  intro y
  have hy : ((moore G).d 0 ((ComplexShape.down ℕ).next 0)).hom y = 0 := by
    rw [d_next_eq_zero_iff _ 0 (k := 0) (by simp), HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  have h := (cls_eq_cls_iff (moore G) 0 (i := 1) (by simp) y 0 hy (map_zero _)).1
    (Subsingleton.elim _ _)
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by rw [hb, sub_zero]⟩

/-- **`mooreConeMap G` is degreewise surjective** for connected `G`. -/
theorem mooreConeMap_surjective (hG : Subsingleton ((moore G).homology 0)) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((mooreConeMap G).app n).hom := by
  refine surjective_of_moore _ (fun k => ?_) n
  rw [mooreConeMap, map_dkLift]
  intro y
  obtain ⟨x, rfl⟩ := diskπ_surjective (moore G) (d_one_surjective G hG) k y
  obtain ⟨w, rfl⟩ := ((ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((coneMooreIso G).hom.f k))) x
  exact ⟨w, rfl⟩

/-- **The loop shift**: `δ : H_{j+1}(N G) ≅ H_j(N (ker mooreConeMap))`. -/
theorem cone_δ_bijective (hG : Subsingleton ((moore G).homology 0)) (j : ℕ) :
    Function.Bijective
      ((mooreSC_shortExact (mooreConeMap_surjective G hG)).δ (j + 1) j rfl).hom :=
  δ_bijective_of_vanish _ j (subsingleton_moore_mooreConeObj G (j + 1)) (subsingleton_moore_mooreConeObj G j)

/-- The kernel of `mooreConeMap G` is connected when `H₁(N G) = 0`. -/
theorem cone_kernel_connected (hG : Subsingleton ((moore G).homology 0))
    (hG1 : Subsingleton ((moore G).homology 1)) :
    Subsingleton ((moore (kerObj (mooreConeMap G))).homology 0) :=
  (cone_δ_bijective G hG 0).2.subsingleton

/-- `mooreConeObj G` has vanishing positive singular homology. -/
theorem subsingleton_NH_mooreConeObj (b : ℕ) (hb : 0 < b) :
    Subsingleton (NH R b (U (mooreConeObj G))) :=
  (BKCompleteness.ProConvergence.nH_vanish_of_moore R (b + 1) (mooreConeObj G)
    (fun k _ => subsingleton_moore_mooreConeObj G k) (subsingleton_moore_mooreConeObj G 0)).2 b hb
    (by omega)

end Cone

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
