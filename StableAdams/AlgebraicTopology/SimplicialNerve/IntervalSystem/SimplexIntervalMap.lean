module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Binerve
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubeFamily
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.ProperIntervalMap

@[expose] public section

/-!
# Interval maps of coherent simplices in global coordinates

For a coherent `n`-simplex `D : T[n] → C`, positions `i ≤ j` and a labelling `ρ` of the interior
positions `i < w < j` by coordinates of a cube `(Δ[1])^ι`, the interval map
`E D i j ρ : (Δ[1])^ι → C(X, Y)` reads the cube point through `ρ`, applies the cube map
`f_{ij} : (Δ[1])^{(i, j)} → C(D_i, D_j)` of the cubical description, and transports the endpoints to
prescribed objects `X = D_i`, `Y = D_j`.

The laws, all pointwise: congruence, restriction along a strictly monotone operator (a coordinate
outside the image is `0`), the positive face (composition) and the collapsed interval (identity).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- The object `i` of `T[n]`. -/
abbrev tt {n : ℕ} (i : Fin (n + 1)) : T.{v} n := SimplicialThickening.mk (ULift.up i)

/-- **Reindexing of cubes** along a map of coordinate types. -/
def reindex {ι ι' : Type v} (ρ : ι' → ι) : Cube ι ⟶ Cube ι' where
  app U := ↾fun x => mkC fun w => cv x (ρ w)
  naturality _ _ _ := rfl

@[simp]
lemma reindex_app {ι ι' : Type v} (ρ : ι' → ι) {U : SimplexCategoryᵒᵖ} (x : (Cube ι).obj U) (w : ι') :
    cv ((reindex ρ).app U x) w = cv x (ρ w) := rfl

/-- Equality of hom objects from equalities of endpoints. -/
lemma homEq {X Y X' Y' : O} (hX : X = X') (hY : Y = Y') :
    EnrichedCategory.Hom (V := SSet.{v}) X Y = EnrichedCategory.Hom (V := SSet.{v}) X' Y' := by
  rw [hX, hY]

/-- **The interval map** of a coherent simplex in global coordinates, with prescribed endpoints. -/
noncomputable def E {n : ℕ} (D : EnrichedFunctor SSet.{v} (T.{v} n) O) (i j : Fin (n + 1)) (hij : i ≤ j)
    {ι : Type v} (ρ : ∀ w : Fin (n + 1), i < w → w < j → ι) {X Y : O} (hX : D.obj (tt i) = X)
    (hY : D.obj (tt j) = Y) : Cube ι ⟶ EnrichedCategory.Hom (V := SSet.{v}) X Y :=
  reindex (fun w : Int (tt.{v} i).as (tt j).as => ρ w.1.down w.2.1 w.2.2) ≫
    (toData _ O D).f (tt i) (tt j) hij ≫ eqToHom (homEq hX hY)

lemma E_app {n : ℕ} (D : EnrichedFunctor SSet.{v} (T.{v} n) O) (i j : Fin (n + 1)) (hij : i ≤ j)
    {ι : Type v} (ρ : ∀ w : Fin (n + 1), i < w → w < j → ι) {X Y : O} (hX : D.obj (tt i) = X)
    (hY : D.obj (tt j) = Y) {U : SimplexCategoryᵒᵖ} (c : (Cube ι).obj U) :
    (E D i j hij ρ hX hY).app U c = (eqToHom (homEq hX hY)).app U
      (((toData _ O D).f (tt i) (tt j) hij).app U
        ((reindex (fun w : Int (tt.{v} i).as (tt j).as => ρ w.1.down w.2.1 w.2.2)).app U c)) := rfl

lemma E_congr {n : ℕ} (D : EnrichedFunctor SSet.{v} (T.{v} n) O) {i j i' j' : Fin (n + 1)} (hi : i = i')
    (hj : j = j') (hij : i ≤ j) (hij' : i' ≤ j') {ι : Type v} (ρ : ∀ w : Fin (n + 1), i < w → w < j → ι)
    (ρ' : ∀ w : Fin (n + 1), i' < w → w < j' → ι)
    (hρ : ∀ w h₁ h₂ h₁' h₂', ρ w h₁ h₂ = ρ' w h₁' h₂') {X Y : O} (hX : D.obj (tt i) = X) (hY : D.obj (tt j) = Y)
    (hX' : D.obj (tt i') = X) (hY' : D.obj (tt j') = Y) :
    E D i j hij ρ hX hY = E D i' j' hij' ρ' hX' hY' := by
  subst hi hj
  obtain rfl : ρ = ρ' := funext fun w => funext fun h₁ => funext fun h₂ => hρ w h₁ h₂ h₁ h₂
  rfl

lemma E_congr_D {n : ℕ} {D D' : EnrichedFunctor SSet.{v} (T.{v} n) O} (hD : D = D') (i j : Fin (n + 1))
    (hij : i ≤ j) {ι : Type v} (ρ : ∀ w : Fin (n + 1), i < w → w < j → ι) {X Y : O} (hX : D.obj (tt i) = X)
    (hY : D.obj (tt j) = Y) (hX' : D'.obj (tt i) = X) (hY' : D'.obj (tt j) = Y) :
    E D i j hij ρ hX hY = E D' i j hij ρ hX' hY' := by
  subst hD; rfl

/-- **Restriction along a strictly monotone operator**, pointwise: the cube point read by the
restricted simplex is the given one on image coordinates and `0` off the image. -/
lemma E_pull {n n' : ℕ} (D : EnrichedFunctor SSet.{v} (T.{v} n) O) (θ : ⦋n'⦌ ⟶ ⦋n⦌)
    (hθ : StrictMono θ.toOrderHom) (i' j' : Fin (n' + 1)) (hij' : i' ≤ j') {ι ι' : Type v}
    (ρ' : ∀ w : Fin (n' + 1), i' < w → w < j' → ι')
    (ρ : ∀ w : Fin (n + 1), θ.toOrderHom i' < w → w < θ.toOrderHom j' → ι)
    {X Y : O} (hX : D.obj (tt (θ.toOrderHom i')) = X) (hY : D.obj (tt (θ.toOrderHom j')) = Y)
    {U : SimplexCategoryᵒᵖ} (c' : (Cube ι').obj U) (c : (Cube ι).obj U)
    (h₁ : ∀ s (hs₁ : i' < s) (hs₂ : s < j'), cv c (ρ (θ.toOrderHom s) (hθ hs₁) (hθ hs₂)) = cv c' (ρ' s hs₁ hs₂))
    (h₀ : ∀ w h₁ h₂, (∀ s, θ.toOrderHom s ≠ w) → cv c (ρ w h₁ h₂) = cst 0 U) :
    (E ((SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{v} D) i' j' hij' ρ' hX hY).app U c' =
      (E D (θ.toOrderHom i') (θ.toOrderHom j') (θ.toOrderHom.monotone hij') ρ hX hY).app U c := by
  have hinj : Function.Injective θ.toOrderHom.uliftMap := fun a b hab => by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    exact congrArg ULift.up (hθ.injective (congrArg ULift.down hab))
  have hpt : (dir θ.toOrderHom.uliftMap (tt i') (tt j') hij').app U
      ((reindex (fun w : Int (tt.{v} i').as (tt j').as => ρ' w.1.down w.2.1 w.2.2)).app U c') =
      (reindex (fun w : Int (tt.{v} (θ.toOrderHom i')).as (tt (θ.toOrderHom j')).as =>
        ρ w.1.down w.2.1 w.2.2)).app U c := by
    funext w
    show cv _ w = cv _ w
    obtain ⟨⟨w⟩, hw₁, hw₂⟩ := w
    by_cases hw : ∃ s, θ.toOrderHom s = w
    · obtain ⟨s, rfl⟩ := hw
      have hs₁ : i' < s := hθ.lt_iff_lt.1 hw₁
      have hs₂ : s < j' := hθ.lt_iff_lt.1 hw₂
      rw [dir_val_of_injective θ.toOrderHom.uliftMap hinj (tt i') (tt j') hij' _ ⟨ULift.up s, hs₁, hs₂⟩ _ rfl]
      exact (h₁ s hs₁ hs₂).symm
    · push Not at hw
      rw [dir_val_notMem θ.toOrderHom.uliftMap (tt i') (tt j') hij' _ ⟨ULift.up w, hw₁, hw₂⟩
        (fun s hs => hw s.down (congrArg ULift.down hs))]
      exact (h₀ w hw₁ hw₂ hw).symm
  rw [E_app]
  erw [E_app]
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toData_comp θ.toOrderHom.uliftMap D (tt i') (tt j') hij') U)
    ((reindex (fun w : Int (tt.{v} i').as (tt j').as => ρ' w.1.down w.2.1 w.2.2)).app U c')
  simp only [NatTrans.comp_app] at h2
  erw [h2, ConcreteCategory.comp_apply, hpt]
  rfl

/-- **The positive face**, pointwise: on a point with coordinate `k` equal to `1`, the interval map
on `[i, j]` is the composite of those on `[i, k]` and `[k, j]`. -/
lemma E_glue {n : ℕ} (D : EnrichedFunctor SSet.{v} (T.{v} n) O) (i k j : Fin (n + 1)) (hik : i ≤ k) (hkj : k ≤ j)
    {ι ι₁ ι₂ : Type v} (ρ : ∀ w : Fin (n + 1), i < w → w < j → ι) (ρ₁ : ∀ w : Fin (n + 1), i < w → w < k → ι₁)
    (ρ₂ : ∀ w : Fin (n + 1), k < w → w < j → ι₂) {X Z Y : O} (hX : D.obj (tt i) = X) (hZ : D.obj (tt k) = Z)
    (hY : D.obj (tt j) = Y) {U : SimplexCategoryᵒᵖ} (c : (Cube ι).obj U) (c₁ : (Cube ι₁).obj U)
    (c₂ : (Cube ι₂).obj U)
    (h₁ : ∀ w hw₁ hw₂, cv c₁ (ρ₁ w hw₁ hw₂) = cv c (ρ w hw₁ (lt_of_lt_of_le hw₂ hkj)))
    (h₂ : ∀ w hw₁ hw₂, cv c₂ (ρ₂ w hw₁ hw₂) = cv c (ρ w (lt_of_le_of_lt hik hw₁) hw₂))
    (hk : ∀ hk₁ hk₂, cv c (ρ k hk₁ hk₂) = cst 1 U) :
    (E D i j (hik.trans hkj) ρ hX hY).app U c =
      (eComp SSet.{v} X Z Y).app U ((E D i k hik ρ₁ hX hZ).app U c₁, (E D k j hkj ρ₂ hZ hY).app U c₂) := by
  have key := (toData _ O D).comp_le (tt i) (tt k) (tt j) hik hkj
  have key' : glue (tt.{v} i).as (tt k).as (tt j).as ≫ ((toData _ O D).f (tt i) (tt j) (hik.trans hkj) ≫
      eqToHom (homEq hX hY)) = (((toData _ O D).f (tt i) (tt k) hik ≫ eqToHom (homEq hX hZ)) ⊗ₘ
        ((toData _ O D).f (tt k) (tt j) hkj ≫ eqToHom (homEq hZ hY))) ≫ eComp SSet.{v} X Z Y := by
    rw [← tensorHom_comp_tensorHom, Category.assoc]
    erw [← CoherentHorn.eComp_eqToHom (x := (toData _ O D).x (tt i)) hX hZ hY]
    simp only [← Category.assoc]
    exact congrArg (· ≫ eqToHom (homEq hX hY)) key
  let x₁ := (reindex (fun w : Int (tt.{v} i).as (tt k).as => ρ₁ w.1.down w.2.1 w.2.2)).app U c₁
  let x₂ := (reindex (fun w : Int (tt.{v} k).as (tt j).as => ρ₂ w.1.down w.2.1 w.2.2)).app U c₂
  have hg : (glue (tt.{v} i).as (tt k).as (tt j).as).app U
      ((x₁, x₂) : (Cube (Int (tt.{v} i).as (tt k).as) ⊗ Cube (Int (tt.{v} k).as (tt j).as) : SSet.{v}).obj U) =
      (reindex (fun w : Int (tt.{v} i).as (tt j).as => ρ w.1.down w.2.1 w.2.2)).app U c := by
    funext w
    obtain ⟨⟨w⟩, hw₁, hw₂⟩ := w
    change (if h : (ULift.up.{v} w : ULift.{v} (Fin (n + 1))) < ULift.up.{v} k then _ else
      if h' : (ULift.up.{v} k : ULift.{v} (Fin (n + 1))) < ULift.up.{v} w then _ else cst 1 U) = cv c (ρ w hw₁ hw₂)
    split_ifs with h h'
    · exact h₁ w hw₁ h
    · exact h₂ w h' hw₂
    · have e : w = k := le_antisymm (not_lt.1 h') (not_lt.1 h)
      subst e
      exact (hk hw₁ hw₂).symm
  have := ConcreteCategory.congr_hom (NatTrans.congr_app key' U)
    ((x₁, x₂) : (Cube (Int (tt.{v} i).as (tt k).as) ⊗ Cube (Int (tt.{v} k).as (tt j).as) : SSet.{v}).obj U)
  rw [E_app, E_app, E_app, ← hg]
  exact this

/-- **Collapsed intervals give identities.** -/
lemma E_self {n : ℕ} (D : EnrichedFunctor SSet.{v} (T.{v} n) O) (i : Fin (n + 1)) {ι : Type v}
    (ρ : ∀ w : Fin (n + 1), i < w → w < i → ι) {X : O} (hX : D.obj (tt i) = X) :
    E D i i le_rfl ρ hX hX = toUnit _ ≫ eId SSet.{v} X := by
  subst hX
  unfold E
  rw [(toData _ O D).f_id]
  erw [eqToHom_refl]
  rfl

end SufCone

end StableAdams.SectionedFibrationClassification
