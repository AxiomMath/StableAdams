module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The free sequential spectrum functors `F_n^{seq}`

`F_n^{seq} K` has levels `C ∧ (C ∧ ⋯ (C ∧ K))` (`k` circles, `suspLevel K k`) in degree `k + n`
and the point `pt` below `n`; the structure maps are identities in degrees `≥ n` and the zero
map in degrees `< n`.  To avoid `m - n` casts the functor is built by recursion on `n`:
`F_0^{seq} = Σ^∞` (`seqSuspension`, identity structure maps) and
`F_{n+1}^{seq} = desusp ∘ F_n^{seq}`, where `desusp X` has levels `pt, X_0, X_1, …`.  The level
formula `(F_n^{seq} K)_{k+n} = C^{∧k} ∧ K` then holds definitionally at each `n` (proved by
induction, an equality of objects), as does `(F_n^{seq} K)_m = pt` for `m < n`.

`F_n^{seq} ⊣ (-)_n` (`seqFreeSpectrumAdj`) is the composite of `Σ^∞ ⊣ (-)_0` and
`desusp ⊣ shift` (`(shift X)_m = X_{m+1}`).
-/

open CategoryTheory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

namespace SeqFree

/-- Maps out of `A ∧ pt` are unique. -/
lemma smash_pt_ext {A X : PtSSet.{0}} (f g : PtSSet.smash A PtSSet.pt ⟶ X) : f = g :=
  NatTrans.ext <| funext fun k => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun a x => by
    obtain rfl : x = (PtSSet.pt.obj k).point := Subsingleton.elim _ _
    have e : StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk (X := A.obj k) a (PtSSet.pt.obj k).point =
        (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.obj (A.obj k) (PtSSet.pt.obj k)).point :=
      StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_right a
    rw [e]
    exact (f.app k).map_point.trans (g.app k).map_point.symm

/-! ### Desuspension and shift -/

/-- Levels of the desuspension: `pt, X_0, X_1, …`. -/
def desuspE (X : Spectrum.{0}) : ℕ → PtSSet.{0}
  | 0 => PtSSet.pt
  | m + 1 => X.E m

/-- Structure maps of the desuspension: zero in degree `0`, then those of `X`. -/
def desuspσ (X : Spectrum.{0}) :
    ∀ m, PtSSet.smash ptCircle (desuspE X m) ⟶ desuspE X (m + 1)
  | 0 => PtSSet.toPt _ ≫ PtSSet.fromPt _
  | m + 1 => X.σ m

/-- The desuspension `X ↦ (pt, X_0, X_1, …)`. -/
def desusp (X : Spectrum.{0}) : Spectrum.{0} where
  E := desuspE X
  σ := desuspσ X

/-- Levelwise maps of desuspensions. -/
def desuspMapF {X Y : Spectrum.{0}} (f : X ⟶ Y) : ∀ m, desuspE X m ⟶ desuspE Y m
  | 0 => 𝟙 _
  | m + 1 => f.f m

/-- The desuspension functor. -/
def desuspFunctor : Spectrum.{0} ⥤ Spectrum.{0} where
  obj := desusp
  map f := ⟨desuspMapF f, fun m => by
    cases m with
    | zero => exact smash_pt_ext _ _
    | succ m => exact f.comm m⟩
  map_id X := Spectrum.hom_ext fun m => by cases m <;> rfl
  map_comp f g := Spectrum.hom_ext fun m => by cases m <;> rfl

/-- The shift `(shift X)_m = X_{m+1}`. -/
def shift (X : Spectrum.{0}) : Spectrum.{0} where
  E m := X.E (m + 1)
  σ m := X.σ (m + 1)

/-- The shift functor. -/
def shiftFunctor : Spectrum.{0} ⥤ Spectrum.{0} where
  obj := shift
  map f := ⟨fun m => f.f (m + 1), fun m => f.comm (m + 1)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Levelwise components of the map out of a desuspension. -/
def desuspLiftF {Y X : Spectrum.{0}} (h : Y ⟶ shift X) : ∀ m, desuspE Y m ⟶ X.E m
  | 0 => PtSSet.fromPt _
  | m + 1 => h.f m

/-- `Hom(desusp Y, X) ≃ Hom(Y, shift X)`. -/
def desuspHomEquiv (Y X : Spectrum.{0}) : (desusp Y ⟶ X) ≃ (Y ⟶ shift X) where
  toFun g := ⟨fun m => g.f (m + 1), fun m => g.comm (m + 1)⟩
  invFun h := ⟨desuspLiftF h, fun m => by
    cases m with
    | zero => exact smash_pt_ext _ _
    | succ m => exact h.comm m⟩
  left_inv g := Spectrum.hom_ext fun m => by
    cases m with
    | zero => exact (PtSSet.fromPt_ext _).symm
    | succ m => rfl
  right_inv _ := rfl

/-- `desusp ⊣ shift`. -/
def desuspAdj : desuspFunctor ⊣ shiftFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := desuspHomEquiv
      homEquiv_naturality_left_symm := fun _ _ =>
        (desuspHomEquiv _ _).injective (((desuspHomEquiv _ _).apply_symm_apply _).trans rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

/-! ### The suspension spectrum functor -/

/-- Levelwise maps of suspension spectra. -/
def suspMapF {A B : PtSSet.{0}} (f : A ⟶ B) : ∀ m, suspLevel A m ⟶ suspLevel B m
  | 0 => f
  | m + 1 => PtSSet.smashMap (𝟙 ptCircle) (suspMapF f m)

lemma suspMapF_id (A : PtSSet.{0}) : ∀ m, suspMapF (𝟙 A) m = 𝟙 _
  | 0 => rfl
  | m + 1 => by
    change PtSSet.smashMap (𝟙 ptCircle) (suspMapF (𝟙 A) m) = 𝟙 _
    rw [suspMapF_id A m]
    exact NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun _ _ => rfl

lemma suspMapF_comp {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    ∀ m, suspMapF (f ≫ g) m = suspMapF f m ≫ suspMapF g m
  | 0 => rfl
  | m + 1 => by
    change PtSSet.smashMap (𝟙 ptCircle) (suspMapF (f ≫ g) m) =
      PtSSet.smashMap (𝟙 ptCircle) (suspMapF f m) ≫ PtSSet.smashMap (𝟙 ptCircle) (suspMapF g m)
    rw [suspMapF_comp f g m, Spectrum.smashMap_id_comp]

/-- The retained sequential suspension spectrum functor `Σ^∞`, on objects `seqSuspension`. -/
def suspFunctor : PtSSet.{0} ⥤ Spectrum.{0} where
  obj := seqSuspension
  map f := ⟨suspMapF f, fun m => by
    change 𝟙 _ ≫ suspMapF f (m + 1) = PtSSet.smashMap (𝟙 ptCircle) (suspMapF f m) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl⟩
  map_id A := Spectrum.hom_ext fun m => suspMapF_id A m
  map_comp f g := Spectrum.hom_ext fun m => suspMapF_comp f g m

/-- Levelwise components of the map out of `Σ^∞ A` determined by `A ⟶ X_0`. -/
def suspLiftF {A : PtSSet.{0}} {X : Spectrum.{0}} (h : A ⟶ X.E 0) : ∀ m, suspLevel A m ⟶ X.E m
  | 0 => h
  | m + 1 => PtSSet.smashMap (𝟙 ptCircle) (suspLiftF h m) ≫ X.σ m

/-- `Hom(Σ^∞ A, X) ≃ Hom(A, X_0)`. -/
def suspHomEquiv (A : PtSSet.{0}) (X : Spectrum.{0}) :
    (seqSuspension A ⟶ X) ≃ (A ⟶ X.E 0) where
  toFun g := g.f 0
  invFun h := ⟨suspLiftF h, fun m => Category.id_comp _⟩
  left_inv g := by
    refine Spectrum.hom_ext fun m => ?_
    induction m with
    | zero => rfl
    | succ m ih =>
      change PtSSet.smashMap (𝟙 ptCircle) (suspLiftF (g.f 0) m) ≫ X.σ m = g.f (m + 1)
      rw [show suspLiftF (X := X) (g.f 0) m = g.f m from ih]
      exact (g.comm m).symm.trans (Category.id_comp _)
  right_inv _ := rfl

/-- `Σ^∞ ⊣ (-)_0`. -/
def suspAdj : suspFunctor ⊣ Spectrum.level 0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := suspHomEquiv
      homEquiv_naturality_left_symm := fun _ _ =>
        (suspHomEquiv _ _).injective (((suspHomEquiv _ _).apply_symm_apply _).trans rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

end SeqFree

open SeqFree

/-- **The free sequential spectrum functor** `F_n^{seq} : PtSSet ⥤ StableAdams.GammaSpaceHomotopyTheory.Spectrum`:
`F_0^{seq} = Σ^∞`, `F_{n+1}^{seq} = desusp ∘ F_n^{seq}`. -/
def seqFreeSpectrum : ℕ → PtSSet.{0} ⥤ Spectrum.{0}
  | 0 => suspFunctor
  | n + 1 => seqFreeSpectrum n ⋙ desuspFunctor

/-- `shift ⋙ (-)_n = (-)_{n+1}`. -/
def shiftLevelIso (n : ℕ) : shiftFunctor ⋙ Spectrum.level n ≅ Spectrum.level (n + 1) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    rfl)

/-- **`F_n^{seq} ⊣ (-)_n`.** -/
def seqFreeSpectrumAdj : ∀ n : ℕ, seqFreeSpectrum n ⊣ Spectrum.level n
  | 0 => suspAdj
  | n + 1 => ((seqFreeSpectrumAdj n).comp desuspAdj).ofNatIsoRight (shiftLevelIso n)

/-- `UF_0K` is literally the retained sequential suspension spectrum. -/
lemma seqFreeSpectrum_zero_obj (A : PtSSet.{0}) : (seqFreeSpectrum 0).obj A = seqSuspension A :=
  rfl

/-- Level formula, degrees `≥ n`: `(F_n^{seq} K)_{k+n} = C^{∧k} ∧ K` (iterated `C ∧ -`). -/
theorem seqFreeSpectrum_level_add (A : PtSSet.{0}) (k : ℕ) :
    ∀ n : ℕ, ((seqFreeSpectrum n).obj A).E (k + n) = suspLevel A k
  | 0 => rfl
  | n + 1 => seqFreeSpectrum_level_add A k n

/-- Level formula, degree `n`: `(F_n^{seq} K)_n = K`. -/
theorem seqFreeSpectrum_level_self (A : PtSSet.{0}) :
    ∀ n : ℕ, ((seqFreeSpectrum n).obj A).E n = A
  | 0 => rfl
  | n + 1 => seqFreeSpectrum_level_self A n

/-- Structure maps in degrees `≥ n` are identities (up to the level identifications). -/
theorem seqFreeSpectrum_σ_add (A : PtSSet.{0}) (k : ℕ) :
    ∀ n : ℕ, ∃ h : PtSSet.smash ptCircle (((seqFreeSpectrum n).obj A).E (k + n)) =
        ((seqFreeSpectrum n).obj A).E (k + n + 1),
      ((seqFreeSpectrum n).obj A).σ (k + n) = eqToHom h
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => seqFreeSpectrum_σ_add A k n

end StableAdams.SectionedFibrationClassification.SymSp
