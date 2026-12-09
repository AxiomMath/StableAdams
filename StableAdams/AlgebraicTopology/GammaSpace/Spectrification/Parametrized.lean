module

public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Shift
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesFiniteLimits
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.UniverseZero.OmegaSpectrum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The parametrized spectrification `G_A^s(S) = (Q ∇ A_S)₀`

For a Γ-space `A` put
`A_S(T) = A(S ∧ T)`, `E(S) = Q ∇ A_S` and `G_A^s(S) = E(S)₀`.

* `shiftFunctor A : FinPt ⥤ GammaSpace`, `S ↦ A_S` (functorial in `S` through `f ∧ T`);
* `GAs A : GammaSpace`: the simplicial Γ-diagram `S ↦ (Q ∇ A_S)₀`, reduced
  (`isReduced_GAsF`: `A_𝟎` is the point, and `Q` of a degreewise-point spectrum is a point);
* `unitG A : A ⟶ GAs A`: the natural comparison `A(S) ≅ A(S ∧ 𝟏) = ∇(A_S)₀ → (Q ∇ A_S)₀`;
* `isGrouplike_of_W'`: for an objectwise weak map `f : A ⟶ B` of special Γ-spaces, `A` is
  grouplike if `B` is.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PtTop

/-! ### Functoriality of `S ↦ A_S` -/

/-- The map `A_S ⟶ A_{S'}`, `A(f ∧ T)`, of a based map `f : S ⟶ S'`. -/
def shiftMap (A : GammaSpace.{u}) {S S' : FinPt} (f : S ⟶ S') : shift A S ⟶ shift A S' :=
  ObjectProperty.homMk
    { app T := A.obj.map (FinPt.smashHom f (𝟙 T))
      naturality T T' g := by
        change A.obj.map (FinPt.smashHom (𝟙 S) g) ≫ A.obj.map (FinPt.smashHom f (𝟙 T')) =
          A.obj.map (FinPt.smashHom f (𝟙 T)) ≫ A.obj.map (FinPt.smashHom (𝟙 S') g)
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact FinPt.smash_hom_ext fun i j => by simp }

lemma shiftMap_app (A : GammaSpace.{u}) {S S' : FinPt} (f : S ⟶ S') (T : FinPt) :
    (shiftMap A f).hom.app T = A.obj.map (FinPt.smashHom f (𝟙 T)) := rfl

/-- **The functor `S ↦ A_S`.** -/
@[simps]
def shiftFunctor (A : GammaSpace.{u}) : FinPt ⥤ GammaSpace.{u} where
  obj S := shift A S
  map f := shiftMap A f
  map_id S := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun T => ?_))
    change A.obj.map (FinPt.smashHom (𝟙 S) (𝟙 T)) = 𝟙 _
    rw [show FinPt.smashHom (𝟙 S) (𝟙 T) = 𝟙 _ from FinPt.smash_hom_ext fun i j => by simp,
      A.obj.map_id]
  map_comp f g := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun T => ?_))
    change A.obj.map (FinPt.smashHom (f ≫ g) (𝟙 T)) =
      A.obj.map (FinPt.smashHom f (𝟙 T)) ≫ A.obj.map (FinPt.smashHom g (𝟙 T))
    rw [← Functor.map_comp]
    congr 1
    exact FinPt.smash_hom_ext fun i j => by simp

/-- The `n`-th level functor `Spectrum ⥤ PtSSet`. -/
@[simps]
def levelFunctor (n : ℕ) : Spectrum.{u} ⥤ PtSSet.{u} where
  obj E := E.E n
  map f := f.f n

/-! ### The Γ-diagram `G_A^s` -/

/-- **`G_A^s : S ↦ (Q ∇ A_S)₀`** as a functor `FinPt ⥤ PtSSet`. -/
def GAsF (A : GammaSpace.{u}) : FinPt ⥤ PtSSet.{u} :=
  shiftFunctor A ⋙ nablaFunctor ⋙ Spectrum.qFunctor ⋙ levelFunctor 0

lemma GAsF_obj (A : GammaSpace.{u}) (S : FinPt) :
    (GAsF A).obj S = (Spectrum.qFunctor.obj (nablaFunctor.obj (shift A S))).E 0 := rfl

lemma GAsF_map (A : GammaSpace.{u}) {S S' : FinPt} (f : S ⟶ S') :
    (GAsF A).map f = Spectrum.qMap (GammaSpace.nablaMap (shiftMap A f)) 0 := rfl

/-- `A_𝟎` is the point Γ-space. -/
lemma subsingleton_shift_zero (A : GammaSpace.{u}) (T : FinPt) (K : SimplexCategoryᵒᵖ) :
    Subsingleton (((shift A (FinPt.of 0)).obj.obj T).obj K) := by
  change Subsingleton ((A.obj.obj (FinPt.of (0 * T.n))).obj K)
  rw [Nat.zero_mul]
  exact A.property K

/-- **`G_A^s` is reduced.** -/
lemma isReduced_GAsF (A : GammaSpace.{u}) : IsReduced (GAsF A) := fun K => by
  change Subsingleton ((Spectrum.qSpectrum (nablaFunctor.obj (shift A (FinPt.of 0)))).E 0 |>.obj K)
  refine subsingleton_colimit _ (fun i K => ?_) K
  have : Subsingleton ((nablaFunctor.obj (shift A (FinPt.of 0))).realPt (0 + i)).X :=
    subsingleton_real _ fun K => subsingleton_shift_zero A _ K
  have := subsingleton_iterLoop i ((nablaFunctor.obj (shift A (FinPt.of 0))).realPt (0 + i))
  exact subsingleton_sing _ K

/-- **The Γ-space `G_A^s`.** -/
def GAs (A : GammaSpace.{u}) : GammaSpace.{u} := ⟨GAsF A, isReduced_GAsF A⟩

/-! ### The unit `A → G_A^s` -/

/-- The isomorphism `A(S) → A(S ∧ 𝟏) = A_S(𝟏)`, `A(s ↦ s ∧ 1)`. -/
def sR (A : GammaSpace.{u}) (S : FinPt) : A.obj.obj S ⟶ (shift A S).obj.obj (FinPt.of 1) :=
  A.obj.map (FinPt.smashRight S (FinPt.of 1) 1)

/-- The level-`0` unit `∇(A_S)₀ → (Q ∇ A_S)₀`. -/
def qU (A : GammaSpace.{u}) (S : FinPt) : (shift A S).nablaLevel 0 ⟶ (GAsF A).obj S :=
  (nablaFunctor.obj (shift A S)).qUnit 0

/-- The component `A(S) → A(S ∧ 𝟏) ≅ ∇(A_S)₀ → (Q ∇ A_S)₀`. -/
def unitGApp (A : GammaSpace.{u}) (S : FinPt) : A.obj.obj S ⟶ (GAsF A).obj S :=
  sR A S ≫ (shift A S).nablaZeroIso.inv ≫ qU A S

lemma nablaZeroIso_inv_naturality {B B' : GammaSpace.{u}} (φ : B ⟶ B') :
    B.nablaZeroIso.inv ≫ GammaSpace.nablaLevelMap φ 0 = φ.hom.app (FinPt.of 1) ≫
      B'.nablaZeroIso.inv :=
  NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun _ => rfl))

/-- **The natural unit `A ⟶ G_A^s`.** -/
def unitG (A : GammaSpace.{u}) : A ⟶ GAs A :=
  ObjectProperty.homMk
    { app := unitGApp A
      naturality S S' f := by
        change A.obj.map f ≫ unitGApp A S' =
          unitGApp A S ≫ Spectrum.qMap (GammaSpace.nablaMap (shiftMap A f)) 0
        have h1 : sR A S ≫ (shiftMap A f).hom.app (FinPt.of 1) = A.obj.map f ≫ sR A S' := by
          change A.obj.map (FinPt.smashRight S (FinPt.of 1) 1) ≫
            A.obj.map (FinPt.smashHom f (𝟙 (FinPt.of 1))) =
              A.obj.map f ≫ A.obj.map (FinPt.smashRight S' (FinPt.of 1) 1)
          rw [← Functor.map_comp, ← Functor.map_comp, FinPt.smashRight_naturality]
          rfl
        have h2 := nablaZeroIso_inv_naturality (shiftMap A f)
        have h3 : GammaSpace.nablaLevelMap (shiftMap A f) 0 ≫ qU A S' =
            qU A S ≫ (GAsF A).map f :=
          Spectrum.qUnit_naturality (GammaSpace.nablaMap (shiftMap A f)) 0
        change A.obj.map f ≫ unitGApp A S' = unitGApp A S ≫ (GAsF A).map f
        unfold unitGApp
        rw [← Category.assoc, ← h1, Category.assoc, ← Category.assoc _ _ (qU A S'), ← h2,
          Category.assoc, h3]
        simp only [Category.assoc] }

lemma unitG_app (A : GammaSpace.{u}) (S : FinPt) : (unitG A).hom.app S = unitGApp A S := rfl

/-! ### Grouplikeness is invariant under objectwise weak maps -/

section Transfer

variable {A B : SpecialGamma.{u}} (f : A ⟶ B)

/-- The level-`n` map of underlying simplicial sets. -/
abbrev fLev (n : ℕ) : lev A n ⟶ lev B n := PtSSet.toSSet.map ((nt f).app (FinPt.of n))

lemma fLev_nat {m n : ℕ} (α : FinPt.of m ⟶ FinPt.of n) :
    PtSSet.toSSet.map (A.obj.obj.map α) ≫ fLev f n = fLev f m ≫ PtSSet.toSSet.map (B.obj.obj.map α) := by
  rw [← Functor.map_comp, ← Functor.map_comp, (nt f).naturality]

/-- `π₀ f(𝟏)` is multiplicative. -/
lemma mapπ₀_fLev_mul (a b : (lev A 1).π₀) :
    SSet.mapπ₀ (fLev f 1) (a * b) = SSet.mapπ₀ (fLev f 1) a * SSet.mapπ₀ (fLev f 1) b := by
  obtain ⟨c, hc⟩ := (segπ₀ A).surjective (a, b)
  have hc' : segπ₀ B (SSet.mapπ₀ (fLev f 2) c) =
      (SSet.mapπ₀ (fLev f 1) a, SSet.mapπ₀ (fLev f 1) b) := by
    rw [segπ₀_apply] at hc ⊢
    obtain ⟨ha, hb⟩ := Prod.mk.inj hc
    refine Prod.ext ?_ ?_
    · change SSet.mapπ₀ (projMap B 0) (SSet.mapπ₀ (fLev f 2) c) = _
      rw [← SSet.mapπ₀_comp_apply, ← fLev_nat, SSet.mapπ₀_comp_apply, ← ha]
    · change SSet.mapπ₀ (projMap B 1) (SSet.mapπ₀ (fLev f 2) c) = _
      rw [← SSet.mapπ₀_comp_apply, ← fLev_nat, SSet.mapπ₀_comp_apply, ← hb]
  rw [π₀_mul_spec A hc, π₀_mul_spec B hc', ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
  exact congrArg (fun φ => SSet.mapπ₀ φ c) (fLev_nat f (FinPt.fold 2))

lemma mapπ₀_fLev_one : SSet.mapπ₀ (fLev f 1) 1 = 1 := by
  rw [π₀_one_def, π₀_one_def, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk ((((nt f).app (FinPt.of 1)).app (op ⦋0⦌)).map_point)

/-- **Grouplikeness descends along objectwise weak maps of special Γ-spaces.** -/
theorem isGrouplike_of_W' (hf : W f) (hB : IsGrouplike B) : IsGrouplike A := by
  have hb := (hf (FinPt.of 1)).bijective_mapπ₀
  refine isGrouplike_of_pi0 A fun c => ?_
  obtain ⟨d', hd'⟩ := exists_inv_of_isGrouplike B hB (SSet.mapπ₀ (fLev f 1) c)
  obtain ⟨d, rfl⟩ := hb.2 d'
  exact ⟨d, hb.1 (by rw [mapπ₀_fLev_mul, hd', mapπ₀_fLev_one])⟩

end Transfer

/-! ### The grouplike case -/

section Grouplike

open StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence

lemma isIso_smashRight_one (S : FinPt) : IsIso (FinPt.smashRight S (FinPt.of 1) 1) := by
  let e := Equiv.ofBijective _ (smashRight_one_bijective S)
  let ginv : FinPt.smashObj S (FinPt.of 1) ⟶ S :=
    ⟨e.symm, e.symm_apply_eq.2 (FinPt.smashRight S (FinPt.of 1) 1).map_zero.symm⟩
  exact ⟨ginv, FinPt.hom_ext fun s => e.symm_apply_apply s,
    FinPt.hom_ext fun s => e.apply_symm_apply s⟩

end Grouplike

end StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
