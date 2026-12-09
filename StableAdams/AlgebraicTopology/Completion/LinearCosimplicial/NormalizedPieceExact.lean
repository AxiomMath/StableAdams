module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.Kernel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.LongExactSequence
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalized pieces of exact sequences of linear objects

For linear structures `L, L'` and a linear map `h : LinearHom L L' φ`:

* `normMap h m : N^{m+1} L ⟶ N^{m+1} L'`; `projAux_fL`: `h` commutes with the dual Dold–Kan
  projection; **`normMap_surjective`**: `normMap h m` is surjective when `h` is;
* for an exact sequence `0 ⟶ K ⟶ A ⟶ B ⟶ 0` of pointed linear objects (`i` injective, `g ∘ i = 0`,
  `ker g ⊆ im i`, `g` surjective): `normKerIso : N^{m+1} K ≅ ker (normMap g m)`, and
  **`subsingleton_homology_normS_succ`** (`H_{j+1}(N^{m+1} A) = 0`, `H_j(N^{m+1} K) = 0` ⟹
  `H_{j+1}(N^{m+1} B) = 0`), **`subsingleton_homology_normS_zero`** (`H_0(N^{m+1} A) = 0` ⟹
  `H_0(N^{m+1} B) = 0`) and **`subsingleton_homology_M0`** (`H_0(M^0 A) = 0` ⟹ `H_0(M^0 B) = 0`).
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

variable {R : Type u} [CommRing R]

section Map

variable {Z Z' : CosimplicialObject SSet.{u}} {L : LinearStructure R Z} {L' : LinearStructure R Z'}
  {φ : Z ⟶ Z'} (h : LinearHom L L' φ)

/-- A linear map on normalized pieces. -/
def normMap (m : ℕ) : normS L m ⟶ normS L' m :=
  kerLift _ (normι L m ≫ h.f (m + 1)) fun p x =>
    LinearMap.mem_ker.1 ((mem_ker_matchingMapMod_iff L' m p _).2 fun i hi => by
      change L'.sL m i hi p (h.fL (m + 1) p x.1) = 0
      rw [← h.fL_sL, ((mem_ker_matchingMapMod_iff L m p x.1).1 x.2) i hi, map_zero])

lemma normMap_val (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (normS L m).obj p) :
    (((normMap h m).app p).hom x).1 = h.fL (m + 1) p x.1 := rfl

/-- A linear map commutes with the dual Dold–Kan projection. -/
lemma projAux_fL (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.M (m + 1)).obj p) (r : ℕ) :
    h.fL (m + 1) p (projAux L m p r x) = projAux L' m p r (h.fL (m + 1) p x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases hr : r < m + 1
    · rw [projAux_succ _ _ _ _ hr, projAux_succ _ _ _ _ hr, map_sub, h.fL_dL, h.fL_sL, ih]
    · simp only [projAux_succ_eq, hr, ↓reduceDIte, ih]

/-- **Surjective linear maps are surjective on normalized pieces.** -/
theorem normMap_surjective (m : ℕ) (hs : ∀ p, Function.Surjective (h.fL (m + 1) p))
    (p : SimplexCategoryᵒᵖ) : Function.Surjective ((normMap h m).app p).hom := by
  intro y
  obtain ⟨x, hx⟩ := hs p y.1
  refine ⟨((normProj L m).app p).hom x, Subtype.ext ?_⟩
  change h.fL (m + 1) p (projAux L m p (m + 1) x) = y.1
  rw [projAux_fL, hx, projAux_of_mem L' m p y.1 ((mem_ker_matchingMapMod_iff L' m p y.1).1 y.2)]

end Map

section Exact

variable {K A B : PtLin R} (i : PtLin.Hom K A) (g : PtLin.Hom A B)
  (hi : ∀ m p, Function.Injective (i.h.fL m p))
  (hig : ∀ m p x, g.h.fL m p (i.h.fL m p x) = 0)
  (hex : ∀ m p x, g.h.fL m p x = 0 → ∃ k, i.h.fL m p k = x)

include hig in
/-- The map `N^{m+1} K ⟶ ker (normMap g m)`. -/
def normKerMap (m : ℕ) : normS K.L m ⟶ kerObj (normMap g.h m) :=
  kerLift _ (normMap i.h m) fun p x => Subtype.ext (hig (m + 1) p x.1)

include hi hex in
lemma normKerMap_bijective (m : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Bijective ((normKerMap i g hig m).app p).hom := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h1 := congrArg (fun z => z.1.1) hxy
    exact Subtype.ext (hi (m + 1) p h1)
  · obtain ⟨k, hk⟩ := hex (m + 1) p y.1.1 (congrArg Subtype.val y.2)
    have hk0 : ∀ j (hj : j < m + 1), K.L.sL m j hj p k = 0 := fun j hj => by
      apply hi m p
      rw [i.h.fL_sL, hk, ((mem_ker_matchingMapMod_iff A.L m p y.1.1).1 y.1.2) j hj, map_zero]
    refine ⟨⟨k, (mem_ker_matchingMapMod_iff K.L m p k).2 hk0⟩, Subtype.ext (Subtype.ext hk)⟩

include hi hex in
/-- **`N^{m+1}` of the kernel is the kernel on `N^{m+1}`.** -/
def normKerIso (m : ℕ) : normS K.L m ≅ kerObj (normMap g.h m) :=
  haveI : ∀ p, IsIso ((normKerMap i g hig m).app p) := fun p =>
    (ConcreteCategory.isIso_iff_bijective _).2 (normKerMap_bijective i g hi hig hex m p)
  haveI := NatIso.isIso_of_isIso_app (normKerMap i g hig m)
  asIso (normKerMap i g hig m)

variable (hs : ∀ n p, Function.Surjective (g.h.fL n p))

include hi hig hex hs in
/-- **The long exact sequence, upward step.** -/
theorem subsingleton_homology_normS_succ (m j : ℕ)
    (hA : Subsingleton ((moore (normS A.L m)).homology (j + 1)))
    (hK : Subsingleton ((moore (normS K.L m)).homology j)) :
    Subsingleton ((moore (normS B.L m)).homology (j + 1)) := by
  have hS := mooreSC_shortExact (normMap_surjective g.h m (hs (m + 1)))
  have hK' : Subsingleton ((mooreSC (normMap g.h m)).X₁.homology j) :=
    subsingleton_homology_of_iso (normKerIso i g hi hig hex m).symm j hK
  refine ⟨fun a b => ?_⟩
  suffices ∀ z : (moore (normS B.L m)).homology (j + 1), z = 0 by rw [this a, this b]
  intro z
  have hz : z ∈ LinearMap.ker (hS.δ (j + 1) j rfl).hom :=
    LinearMap.mem_ker.2 (Subsingleton.elim _ _)
  rw [ker_δ hS] at hz
  obtain ⟨w, rfl⟩ := hz
  have hw : w = 0 := @Subsingleton.elim _ hA _ _
  rw [hw, map_zero]

include hs in
/-- **The long exact sequence in degree zero.** -/
theorem subsingleton_homology_normS_zero (m : ℕ)
    (hA : Subsingleton ((moore (normS A.L m)).homology 0)) :
    Subsingleton ((moore (normS B.L m)).homology 0) := by
  have he : Epi (((normalizedMooreComplex (ModuleCat.{u} R)).map (normMap g.h m)).f 0) :=
    (ModuleCat.epi_iff_surjective _).2 (moore_surjective (normMap_surjective g.h m (hs (m + 1))) 0)
  have hE := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    ((normalizedMooreComplex (ModuleCat.{u} R)).map (normMap g.h m)) 0
    (fun j hj => by simp at hj)
  have hsurj := (ModuleCat.epi_iff_surjective _).1 hE
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  rw [Subsingleton.elim a' b']

include hs in
/-- **Degree zero in cosimplicial degree zero.** -/
theorem subsingleton_homology_M0 (hA : Subsingleton ((moore (A.L.M 0)).homology 0)) :
    Subsingleton ((moore (B.L.M 0)).homology 0) := by
  have he : Epi (((normalizedMooreComplex (ModuleCat.{u} R)).map (g.h.f 0)).f 0) :=
    (ModuleCat.epi_iff_surjective _).2 (moore_surjective (hs 0) 0)
  have hE := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    ((normalizedMooreComplex (ModuleCat.{u} R)).map (g.h.f 0)) 0 (fun j hj => by simp at hj)
  have hsurj := (ModuleCat.epi_iff_surjective _).1 hE
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  rw [Subsingleton.elim a' b']

end Exact

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
