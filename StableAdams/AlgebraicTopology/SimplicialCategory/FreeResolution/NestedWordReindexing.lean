module

public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NestedWord
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NestedWordFaces
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reindexing, functoriality and evaluation of the nested words

* `U_image`: for a monotone `u : J → J'` and `c' : J' ⥤ C`, the words of the restricted chain
  `c' ∘ u` on a flag are the words of `c'` on the direct-image flag (collapsed intervals give
  empty words, erased by normalization);
* `U_map`: a functor `G : C ⥤ D` acts levelwise (`homAtMap`) and takes the words of `c` to
  those of `G ∘ c`;
* `U_eval`: evaluating all bracket levels (`NormalizedFreeResolution.FreeRes.aug`) of a word on a monotone flag
  gives the composite `c(a → b)`;
* `sset_natural_of_δ_σ`: a family of maps of simplicial sets commuting with all faces and
  degeneracies is natural.
-/

open CategoryTheory Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd

variable {X : Cat.{u, u}}

/-- **Ordinal reindexing**: direct images of flags. -/
theorem U_image {J J' : Type*} [LinearOrder J] [Fintype J] [LinearOrder J'] [Fintype J']
    (u : J → J') (hu : Monotone u) (c' : J' ⥤ X) :
    ∀ (q : ℕ) (F : Fin q → Set J) (a b : J) (h : a ≤ b),
      U (hu.functor ⋙ c') q F a b h = U c' q (fun k => u '' F k) (u a) (u b) (hu h)
  | 0, _, _, _, _ => rfl
  | q + 1, F, a, b, h => by
    rw [U_succ, U_succ]
    exact pathProd_image (D := Lev X (q + 1)) u hu c'.obj (F 0) _
      (fun s t h => brk X (U c' q (fun k => u '' (F ∘ Fin.succ) k) s t h))
      (fun s h => by rw [U_self, brk_id]; rfl)
      (fun s t h => by rw [U_image u hu c' q]) b a h

/-- **Functoriality in `C`.** -/
theorem U_map {J : Type*} [LinearOrder J] [Fintype J] (c : J ⥤ X) {Y : Cat.{u, u}} (G : X ⟶ Y) :
    ∀ (q : ℕ) (F : Fin q → Set J) (a b : J) (h : a ≤ b),
      homAtMap G q (U c q F a b h) = U (c ⋙ G.toFunctor) q F a b h
  | 0, _, _, _, _ => rfl
  | q + 1, F, a, b, h => by
    rw [U_succ, U_succ]
    refine (pathProd_map (D := Lev X (q + 1)) (o := c.obj) _ (levMap G (q + 1)) (F 0) b a h).trans
      ?_
    refine pathProd_congr (D := Lev Y (q + 1)) _ _ _ _ b a h (fun _ _ _ => Iff.rfl)
      fun s t hst _ _ => ?_
    change homAtMap G (q + 1) (brk X _) = _
    rw [homAtMap_brk, U_map c G q]

/-- **Full evaluation** of a word on a monotone flag is the composite. -/
theorem U_eval {J : Type*} [LinearOrder J] [Fintype J] (c : J ⥤ X) :
    ∀ (q : ℕ) (F : Fin (q + 1) → Set J), Monotone F → ∀ (a b : J) (h : a ≤ b),
      homMap (NormalizedFreeResolution.FreeRes.aug X q) (toX_opMap_obj X _) (U c (q + 1) F a b h) =
        U c 0 Fin.elim0 a b h
  | 0, F, hF, a, b, h => by
    have e : NormalizedFreeResolution.FreeRes.aug X 0 = dd 0 (0 : Fin 1).val X :=
      (opMap_elim0_one X).trans (dd_zero X 0).symm
    rw [homMap_congr e (toX_opMap_obj X _) (toX_dd 0 0), U_face c 0 0 F hF a b h]
    rfl
  | q + 1, F, hF, a, b, h => by
    have e : NormalizedFreeResolution.FreeRes.aug X (q + 1) = dd (q + 1) (0 : Fin (q + 2)).val X ≫
        NormalizedFreeResolution.FreeRes.aug X q := by
      rw [← resolution_δ_eq_dd X q 0]
      exact (aug_naturality X _ (SimplexCategory.δ (0 : Fin (q + 2))).toOrderHom.monotone).symm
    rw [homMap_congr e (toX_opMap_obj X _)
      (fun a => (toX_opMap_obj X _ _).trans (toX_dd (q + 1) 0 a))]
    change homMap (NormalizedFreeResolution.FreeRes.aug X q) (toX_opMap_obj X _)
      (homMap (dd (q + 1) (0 : Fin (q + 2)).val X) (toX_dd (q + 1) 0) (U c (q + 2) F a b h)) = _
    rw [U_face c (q + 1) 0 F hF a b h, U_eval c q (F ∘ Fin.succAbove 0)
      (hF.comp (Fin.strictMono_succ.monotone)) a b h]

/-! ### Naturality from faces and degeneracies -/

/-- **A family of maps of simplicial sets commuting with all faces and degeneracies is
natural.** -/
theorem sset_natural_of_δ_σ {A B : SSet.{u}} (f : ∀ n : ℕ, A.obj (op (SimplexCategory.mk n)) →
      B.obj (op (SimplexCategory.mk n)))
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (x : A.obj (op (SimplexCategory.mk (n + 1)))),
      f n (A.δ i x) = B.δ i (f (n + 1) x))
    (hσ : ∀ (n : ℕ) (i : Fin (n + 1)) (x : A.obj (op (SimplexCategory.mk n))),
      f (n + 1) (A.σ i x) = B.σ i (f n x)) :
    ∀ (N m n : ℕ), m + n ≤ N → ∀ (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
      (x : A.obj (op (SimplexCategory.mk n))), f m (A.map θ.op x) = B.map θ.op (f n x) := by
  intro N
  induction N with
  | zero =>
    intro m n hmn θ x
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    simp
  | succ N ih =>
    intro m n hmn θ x
    by_cases hinj : Function.Injective θ.toOrderHom
    · by_cases hsurj : Function.Surjective θ.toOrderHom
      · have hmn' : m = n := by
          have := Fintype.card_of_bijective ⟨hinj, hsurj⟩
          simpa using this
        subst hmn'
        have : IsIso θ := SimplexCategory.isIso_of_bijective ⟨hinj, hsurj⟩
        rw [SimplexCategory.eq_id_of_isIso θ]
        simp
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
          rcases n with _ | n'
          · exact absurd (fun y => ⟨0, Subsingleton.elim _ _⟩) hsurj
          · exact ⟨n', rfl⟩
        obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hsurj
        rw [op_comp, A.map_comp, B.map_comp]
        change f m (A.map θ'.op (A.δ i x)) = B.map θ'.op (B.δ i (f (n' + 1) x))
        rw [← hδ, ih m n' (by omega) θ' _]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        rcases m with _ | m'
        · exact absurd (fun a b _ => Subsingleton.elim a b) hinj
        · exact ⟨m', rfl⟩
      obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hinj
      rw [op_comp, A.map_comp, B.map_comp]
      change f (m' + 1) (A.σ i (A.map θ'.op x)) = B.σ i (B.map θ'.op (f n x))
      rw [hσ, ih m' n (by omega) θ' x]

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc
