module

public import Mathlib.Algebra.Exact.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.FiberExactSequenceUniverseZero
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.Adjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Low homotopy groups of a strict pullback along a level fibration

Consequences of the fibre sequence (`fib_exact₁`, `fib_exact₂`, `fib_exact₃`). Let `P = X ×_D Y` be an actual strict
pullback of sequential spectra along a level fibration `a : X ⟶ D`, with `π_q X = 0` for `q < 0`,
`π_q D = π_q Y = 0` for `q ≠ 0`, and `a_* : π₀ X → π₀ D` bijective (the shape of the rank cospan `k → H R ← Hℤ`):

* **`isLevelFibration_of_isPullback`**: level fibrations are stable under strict pullback;
* **`fibA_le_zero`**: the strict fibre `G` of `a` has `π_q G = 0` for `q ≤ 0`;
* `fibSnd`, **`fibSnd_isPullback`**: `G` is also the strict fibre of the second projection `P ⟶ Y`;
* **`pb_neg`**: `π_q P = 0` for `q < 0`; **`pb_zero`**: `π₀ P → π₀ Y` is bijective.

Only exactness is used; no connecting map is identified.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

section Alg

set_option linter.unusedSectionVars false

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {f : A → B} {g : B → C}

lemma exact_injective_of_subsingleton {g : B →+ C} (h : Function.Exact f ⇑g) [Subsingleton A]
    (hf0 : ∀ a, f a = 0) : Function.Injective g := by
  refine (injective_iff_map_eq_zero g).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (h x).1 hx
  exact hf0 y

lemma exact_surjective_of_subsingleton (h : Function.Exact f g) [Subsingleton C] : Function.Surjective f :=
  fun x => (h x).1 (Subsingleton.elim _ _)

lemma exact_eq_zero_of_surjective (h : Function.Exact f g) (hf : Function.Surjective f) (y : B) : g y = 0 := by
  obtain ⟨x, rfl⟩ := hf y
  exact (h _).2 ⟨x, rfl⟩

lemma exact_subsingleton (h : Function.Exact f g) (hf : ∀ a, f a = 0) (hg : ∀ b, g b = 0) : Subsingleton B :=
  ⟨fun x y => by
    obtain ⟨a, rfl⟩ := (h x).1 (hg x)
    obtain ⟨b, rfl⟩ := (h y).1 (hg y)
    rw [hf a, hf b]⟩

end Alg

lemma isLevelFibration_of_isPullback {P X Y D : Spectrum.{0}} {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ D}
    {b : Y ⟶ D} (h : IsPullback fst snd a b) (ha : IsLevelFibration a) : IsLevelFibration snd := fun n => by
  have : PreservesLimitsOfSize.{0, 0} toSSet.{0} := StableAdams.DisjointBasepointAdjunction.plusAdj.rightAdjoint_preservesLimits
  exact MorphismProperty.of_isPullback (h.map (level n ⋙ toSSet)) (ha n)

lemma sub_of_isZero {X : Spectrum.{0}} {q : ℤ} (h : IsZero (X.stableHomotopyGroup q)) :
    Subsingleton (X.stableHomotopyGroup q) :=
  (AddCommGrpCat.isZero_iff_subsingleton).1 h

lemma exists_fibre {X D : Spectrum.{0}} (a : X ⟶ D) : ∃ (G : Spectrum.{0}) (i : G ⟶ X), IsPullback i (toZero G) a (fromZero D) := by
  have e : pullback.snd a (fromZero D) = Spectrum.toZero _ := isTerminalZero.hom_ext _ _
  exact ⟨_, _, e ▸ IsPullback.of_hasPullback a (fromZero D)⟩

section Fibre

variable {G X D : Spectrum.{0}} (a : X ⟶ D) (ha : IsLevelFibration a) (i : G ⟶ X)
  (hG : IsPullback i (toZero G) a (fromZero D))
  (hX : ∀ q < 0, Subsingleton (X.stableHomotopyGroup q)) (hD : ∀ q ≠ 0, Subsingleton (D.stableHomotopyGroup q))
  (ha0 : Function.Bijective (stableHomotopyGroupMap a 0))

include ha hG hX hD ha0

lemma fibA_le_zero' (q : ℤ) (hq : q ≤ 1) : Subsingleton (G.stableHomotopyGroup (q - 1)) := by
  have ex3 := fib_exact₃ a ha i hG q
  refine exact_subsingleton ex3 (fun y => ?_) (fun x => ?_)
  · by_cases h0 : q = 0
    · subst h0
      exact exact_eq_zero_of_surjective (fib_exact₂ a ha i hG 0) ha0.2 y
    · have := hD q h0
      rw [Subsingleton.elim y 0, map_zero]
  · rcases hq.lt_or_eq with hq | rfl
    · have := hX (q - 1) (by omega)
      exact Subsingleton.elim _ _
    · have ex1 := fib_exact₁ a ha i hG (1 - 1)
      have hinj : Function.Injective (stableHomotopyGroupMap a (1 - 1)) := by rw [sub_self]; exact ha0.1
      refine hinj ?_
      rw [map_zero]
      exact (ex1 _).2 ⟨x, rfl⟩

/-- **The fibre of `a` has no homotopy in degrees `≤ 0`.** -/
theorem fibA_le_zero (r : ℤ) (hr : r ≤ 0) : Subsingleton (G.stableHomotopyGroup r) := by
  have := fibA_le_zero' a ha i hG hX hD ha0 (r + 1) (by omega)
  rwa [add_sub_cancel_right] at this

end Fibre

section Pullback

variable {P X Y D : Spectrum.{0}} {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ D} {b : Y ⟶ D}
  (hpb : IsPullback fst snd a b)

/-- The strict fibre of the second projection, as the lift of the fibre of `a`. -/
def fibSnd {G : Spectrum.{0}} {i : G ⟶ X} (hG : IsPullback i (toZero G) a (fromZero D)) : G ⟶ P :=
  hpb.lift i (toZero G ≫ fromZero Y) (by rw [hG.w, Category.assoc, isZero_zero.eq_of_src (fromZero Y ≫ b)])

lemma fibSnd_fst {G : Spectrum.{0}} {i : G ⟶ X} (hG : IsPullback i (toZero G) a (fromZero D)) :
    fibSnd hpb hG ≫ fst = i :=
  hpb.lift_fst _ _ _

/-- **`G` is the strict fibre of the second projection.** -/
theorem fibSnd_isPullback {G : Spectrum.{0}} {i : G ⟶ X} (hG : IsPullback i (toZero G) a (fromZero D)) :
    IsPullback (fibSnd hpb hG) (toZero G) snd (fromZero Y) := by
  refine IsPullback.of_right ?_ (hpb.lift_snd _ _ _) hpb
  rw [fibSnd_fst, isZero_zero.eq_of_src (fromZero Y ≫ b) (fromZero D)]
  exact hG

variable (ha : IsLevelFibration a)
  (hX : ∀ q < 0, Subsingleton (X.stableHomotopyGroup q)) (hD : ∀ q ≠ 0, Subsingleton (D.stableHomotopyGroup q))
  (hY : ∀ q ≠ 0, Subsingleton (Y.stableHomotopyGroup q)) (ha0 : Function.Bijective (stableHomotopyGroupMap a 0))

include hpb ha hX hD hY ha0

/-- **The pullback is connective.** -/
theorem pb_neg (q : ℤ) (hq : q < 0) : Subsingleton (P.stableHomotopyGroup q) := by
  obtain ⟨G, i, hG⟩ := exists_fibre a
  have hj := fibSnd_isPullback hpb hG
  have hsnd := isLevelFibration_of_isPullback hpb ha
  have := fibA_le_zero a ha i hG hX hD ha0 q hq.le
  have := hY q hq.ne
  exact exact_subsingleton (fib_exact₁ snd hsnd _ hj q) (fun x => by rw [Subsingleton.elim x 0, map_zero])
    (fun _ => Subsingleton.elim _ _)

/-- **The second projection is bijective on `π₀`.** -/
theorem pb_zero : Function.Bijective (stableHomotopyGroupMap snd 0) := by
  obtain ⟨G, i, hG⟩ := exists_fibre a
  have hj := fibSnd_isPullback hpb hG
  have hsnd := isLevelFibration_of_isPullback hpb ha
  constructor
  · have := fibA_le_zero a ha i hG hX hD ha0 0 le_rfl
    exact exact_injective_of_subsingleton (g := (stableHomotopyGroupMap snd 0).hom) (fib_exact₁ snd hsnd _ hj 0)
      (fun x => by rw [Subsingleton.elim x 0, map_zero])
  · have := fibA_le_zero a ha i hG hX hD ha0 (0 - 1) (by norm_num)
    intro y
    exact (fib_exact₂ snd hsnd _ hj 0 y).1 (Subsingleton.elim _ _)

end Pullback

end StableAdams.AlgebraicPermutativeCategories.RankLocal
