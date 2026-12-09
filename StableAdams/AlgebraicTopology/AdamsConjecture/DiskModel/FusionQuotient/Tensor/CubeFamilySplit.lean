module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.CubeFamilyAppend
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Restriction
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Splitting
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.PreSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The juxtaposed cube family splits into the two cube families

* `appDimL`, `appDimR`, `psiL`, `psiR`: the dims of the halves of the `Fin.append` form (`appD`) are the
  original dims, and the corresponding coordinate casts;
* **`cubeF_half_left`**, **`cubeF_half_right`**: each half of the `Fin.append`-form string carries the cube family
  of the corresponding original string (`appStr_left/right`, `rad_cvec_of_heq`, `cubeF_fuse_idx`);
* `smashProd_map`: smash pairs are natural in both factors;
* `appSplit`, **`cubeF_app_split`**: the cube family of the juxtaposition (`parTens`), read through the
  coordinate splitting `appSplit`, is the smash pair of the two cube families (`cubeF_app_D`, `cubeF_split`) — the block-level tensor law of the leg `b`.
-/

open unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n n' : ℕ}

theorem appDimL (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (b : Fin (n + 1)) :
    e b + 1 = (appD e e' ∘ lft) b := by
  show e b + 1 = Fin.append (fun b => e b + 1) (fun b => e' b + 1) (Fin.castAdd (n' + 1) b)
  rw [Fin.append_left]

theorem appDimR (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (b : Fin (n' + 1)) :
    e' b + 1 = (appD e e' ∘ rgt) b := by
  show e' b + 1 = Fin.append (fun b => e b + 1) (fun b => e' b + 1) (Fin.natAdd (n + 1) b)
  rw [Fin.append_right]

/-- The left coordinate cast. -/
def psiL (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (p : Σ b : Fin (n + 1), Fin (e b + 1)) :
    Σ b : Fin (n + 1), Fin ((appD e e' ∘ lft) b) := ⟨p.1, Fin.cast (appDimL e e' p.1) p.2⟩

/-- The right coordinate cast. -/
def psiR (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (p : Σ b : Fin (n' + 1), Fin (e' b + 1)) :
    Σ b : Fin (n' + 1), Fin ((appD e e' ∘ rgt) b) := ⟨p.1, Fin.cast (appDimR e e' p.1) p.2⟩

theorem appXD_left_heq (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (b : Fin (n + 1)) : HEq (x b) (appXD e e' x x' (lft b)) :=
  ((appXD_heq e e' x x' (lft b)).trans (appStr_left n e e' x x' b)).symm

theorem appXD_right_heq (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (b : Fin (n' + 1)) : HEq (x' b) (appXD e e' x x' (rgt b)) :=
  ((appXD_heq e e' x x' (rgt b)).trans (appStr_right n e e' x x' b)).symm

/-- **The left half carries the first cube family.** -/
theorem cubeF_half_left (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (s : Par (n + 1)) :
    OnePoint.map (fuseVec (psiL e e')) (cubeF (appD e e' ∘ lft) (restrStr (appD e e') lft (appXD e e' x x'), s)) =
      cubeF (fun b => e b + 1) (x, s) := by
  have hr : ∀ b, (rad (x b) : ℝ) = rad (restrStr (appD e e') lft (appXD e e' x x') b) := fun b =>
    (rad_cvec_of_heq (appDimL e e' b) _ _ (appXD_left_heq e e' x x' b)).1
  refine cubeF_fuse_idx s s id (restrStr (appD e e') lft (appXD e e' x x')) x (fun j k => rfl)
    Function.surjective_id (fun j => (hr j).le) (fun j => ⟨j, rfl, hr j, Or.inl rfl⟩) (psiL e e') (fun p => rfl)
    (fun _ j' k => ?_)
  exact (rad_cvec_of_heq (appDimL e e' j') _ _ (appXD_left_heq e e' x x' j')).2 k

/-- **The right half carries the second cube family.** -/
theorem cubeF_half_right (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (s' : Par (n' + 1)) :
    OnePoint.map (fuseVec (psiR e e')) (cubeF (appD e e' ∘ rgt) (restrStr (appD e e') rgt (appXD e e' x x'), s')) =
      cubeF (fun b => e' b + 1) (x', s') := by
  have hr : ∀ b, (rad (x' b) : ℝ) = rad (restrStr (appD e e') rgt (appXD e e' x x') b) := fun b =>
    (rad_cvec_of_heq (appDimR e e' b) _ _ (appXD_right_heq e e' x x' b)).1
  refine cubeF_fuse_idx s' s' id (restrStr (appD e e') rgt (appXD e e' x x')) x' (fun j k => rfl)
    Function.surjective_id (fun j => (hr j).le) (fun j => ⟨j, rfl, hr j, Or.inl rfl⟩) (psiR e e') (fun p => rfl)
    (fun _ j' k => ?_)
  exact (rad_cvec_of_heq (appDimR e e' j') _ _ (appXD_right_heq e e' x x' j')).2 k

theorem smashProd_map {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B] [Zero A] [Zero B] (f : A → A')
    (g : B → B') (a : OnePoint A) (b : OnePoint B) :
    OnePoint.map (Prod.map f g) (smashProd a b) = smashProd (OnePoint.map f a) (OnePoint.map g b) := by
  induction a using OnePoint.rec with
  | infty => rw [smashProd_infty_left]; rfl
  | coe a =>
    induction b using OnePoint.rec with
    | infty => rw [smashProd_infty_right]; rfl
    | coe b => rw [smashProd_coe]; rfl

/-- The coordinate splitting of a juxtaposition. -/
def appSplit (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (w : BVec fun b => appE n e e' b + 1) :
    BVec (fun b => e b + 1) × BVec (fun b => e' b + 1) :=
  Prod.map (fuseVec (psiL e e')) (fuseVec (psiR e e')) (restrPair (appD e e') (fuseVec (appPsi e e') w))

/-- **The block-level tensor law of the leg `b`.** -/
theorem cubeF_app_split (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (s : Par (n + 1)) (s' : Par (n' + 1)) :
    OnePoint.map (appSplit e e') (cubeF (fun b => appE n e e' b + 1) (appStr n e e' x x', parTens s s')) =
      smashProd (cubeF (fun b => e b + 1) (x, s)) (cubeF (fun b => e' b + 1) (x', s')) := by
  have h1 := cubeF_app_D e e' x x' s s'
  have h2 := cubeF_split (appD e e') (appXD e e' x x') s s'
  rw [← h1] at h2
  have key : ∀ a : OnePoint (BVec fun b => appE n e e' b + 1), OnePoint.map (appSplit e e') a =
      OnePoint.map (Prod.map (fuseVec (psiL e e')) (fuseVec (psiR e e')))
        (OnePoint.map (restrPair (appD e e')) (OnePoint.map (fuseVec (appPsi e e')) a)) := by
    intro a
    induction a using OnePoint.rec <;> rfl
  rw [key, h2, smashProd_map, cubeF_half_left, cubeF_half_right]

end StableAdams.ArithmeticFractureSquare.Coherent
