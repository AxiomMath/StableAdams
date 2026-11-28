module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.SplitCoaugmented
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The row and column splittings of the double resolution

Supporting API for `affine-completion-finite-product-projections`: the two splitting claims of
`proof-double-affine-resolution-product-span`, for an arbitrary monad `T` on `SSet`.

* `unitT T X : X ⟶ Tot (C_T X)`, the totalized coaugmentation, and its naturality;
* **columns** (`algRightSplitting`): for a `T`-algebra `(M, α)` the maps `q_n = T^{n+1} α` are a
  right splitting of `M ⟶ C_T M`; hence `unitT T M` is a weak equivalence
  (`isWeakEquivalence_unitT_of_algebra`). Free algebras (`α = μ`) and products of algebras;
* **rows** (`RowData`, `RowData.leftSplitting`, `mapLeftSplitting`): data
  `ψ_n : Z^{n+1} ⟶ T Z^n`, `ψ_{-1} : Z^0 ⟶ T S` for a coaugmented `ε : S ⟶ Z` give the left
  splitting `q = T ψ ≫ μ` of `T S ⟶ T Z^•`, and applying any functor preserves left splittings;
  the instances are the resolution itself (`ψ = 𝟙`) and a product of two resolutions
  (`ψ = m`, the lax monoidal structure, the record's simultaneous tensor splitting).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AffineProducts

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.SplitAugmentedTot

variable (T : Monad SSet.{u})

/-! ### The totalized unit -/

/-- The totalized coaugmentation `X ⟶ Tot (C_T X)`. -/
def unitT (X : SSet.{u}) : X ⟶ Tot.obj (resolution T X) := totLift (augmentedResolution T X).hom

lemma unitT_eq_augmentation (X : SSet.{u}) :
    unitT T X = augmentation (augmentedResolution T X).hom := rfl

/-- Naturality of the totalized unit. -/
theorem unitT_naturality {X Y : SSet.{u}} (φ : X ⟶ Y) :
    φ ≫ unitT T Y = unitT T X ≫ Tot.map (resolutionMap T φ) := by
  refine (comp_totLift φ _).trans (Eq.trans ?_ (totLift_comp _ (resolutionMap T φ)).symm)
  congr 1
  refine NatTrans.ext (funext fun n => ?_)
  change 𝟙 _ ≫ φ ≫ coaug T Y n = 𝟙 _ ≫ coaug T X n ≫ pwMap T (n.len + 1) φ
  rw [Category.id_comp, Category.id_comp]
  exact (wordMap_natural T X φ (Fin.elim0 : Fin 0 → Fin (n.len + 1)) (monotone_elim0 _)).symm

/-! ### Columns: algebras -/

lemma map_comp_id {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (e : f ≫ g = 𝟙 X) :
    T.map f ≫ T.map g = 𝟙 _ := by
  rw [← T.map_comp, e, T.map_id]

lemma map_comp_eq₂ {X Y Y' Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (e : f ≫ g = f' ≫ g') : T.map f ≫ T.map g = T.map f' ≫ T.map g' := by
  rw [← T.map_comp, e, T.map_comp]

section Algebra

variable {T} {M : SSet.{u}} (α : T.obj M ⟶ M)

/-- `T^n α : T^{n+1} M ⟶ T^n M`. -/
def algQ (n : ℕ) : pw T (n + 1) M ⟶ pw T n M :=
  match n with
  | 0 => α
  | n + 1 => T.map (algQ n)

variable (hη : T.η.app M ≫ α = 𝟙 M) (hμ : T.μ.app M ≫ α = T.map α ≫ α)

include hη in
lemma algQ_δ_last (n : ℕ) :
    (resolution T M).δ (Fin.last (n + 1)) ≫ algQ α (n + 1) = 𝟙 _ := by
  induction n with
  | zero =>
    change (resolution T M).δ (1 : Fin 2) ≫ T.map α = 𝟙 _
    rw [resolution_δ_one_zero]
    exact map_comp_id T hη
  | succ n ih =>
    rw [← Fin.succ_last, resolution_δ_succ]
    exact map_comp_id T ih

lemma algQ_δ_zero (n : ℕ) :
    (resolution T M).δ (0 : Fin (n + 2)) ≫ algQ α (n + 1) =
      algQ α n ≫ T.η.app (pw T n M) := by
  rw [resolution_δ_zero]
  exact (T.η.naturality (algQ α n)).symm

lemma algQ_δ_castSucc (n : ℕ) (i : Fin (n + 2)) :
    (resolution T M).δ i.castSucc ≫ algQ α (n + 2) = algQ α (n + 1) ≫ (resolution T M).δ i := by
  induction n with
  | zero =>
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, resolution_δ_zero, resolution_δ_zero]
      exact (T.η.naturality (algQ α 1)).symm
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [show (Fin.succ (0 : Fin 1)).castSucc = Fin.succ (0 : Fin 2) from rfl,
        resolution_δ_succ, resolution_δ_zero]
      change T.map _ ≫ T.map (T.map α) = T.map α ≫ (resolution T M).δ (1 : Fin 2)
      rw [resolution_δ_one_zero]
      exact map_comp_eq₂ T (T.η.naturality α).symm
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, resolution_δ_zero, resolution_δ_zero]
      exact (T.η.naturality (algQ α (n + 2))).symm
    | succ j =>
      rw [← Fin.succ_castSucc, resolution_δ_succ, resolution_δ_succ]
      exact map_comp_eq₂ T (ih j)

lemma algQ_σ_castSucc (n : ℕ) (i : Fin (n + 1)) :
    (resolution T M).σ i.castSucc ≫ algQ α (n + 1) = algQ α (n + 2) ≫ (resolution T M).σ i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Fin.castSucc_zero, resolution_σ_zero, resolution_σ_zero]
    exact (T.μ.naturality (algQ α 0)).symm
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, resolution_σ_zero, resolution_σ_zero]
      exact (T.μ.naturality (algQ α (n + 1))).symm
    | succ j =>
      rw [← Fin.succ_castSucc, resolution_σ_succ, resolution_σ_succ]
      exact map_comp_eq₂ T (ih j)

include hμ in
lemma algQ_σ_last (n : ℕ) :
    (resolution T M).σ (Fin.last (n + 1)) ≫ algQ α (n + 1) = algQ α (n + 2) ≫ algQ α (n + 1) := by
  induction n with
  | zero =>
    rw [show (Fin.last 1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, resolution_σ_succ,
      resolution_σ_zero]
    exact map_comp_eq₂ T hμ
  | succ n ih =>
    rw [← Fin.succ_last, resolution_σ_succ]
    exact map_comp_eq₂ T ih

/-- **The algebra splitting**: `q_0 = α`, `q_{n+1} = T^{n+1} α` is a right splitting of the
coaugmented resolution `M ⟶ C_T M`. -/
def algRightSplitting : RightSplitting (augmentedResolution T M).hom where
  q₀ := α
  q n := algQ α (n + 1)
  coaug_q₀ := by
    change (augmentedResolution T M).hom.app ⦋0⦌ ≫ α = 𝟙 _
    rw [augmentedResolution_hom_app_zero]
    exact hη
  δ_last_q n := algQ_δ_last α hη n
  δ_zero_q_zero := by
    change (resolution T M).δ 0 ≫ algQ α 1 = α ≫ (augmentedResolution T M).hom.app ⦋0⦌
    rw [algQ_δ_zero, augmentedResolution_hom_app_zero]
    rfl
  δ_castSucc_q n i := algQ_δ_castSucc α n i
  σ_castSucc_q n i := algQ_σ_castSucc α n i
  σ_zero_q₀ := by
    change (resolution T M).σ (0 : Fin 1) ≫ α = T.map α ≫ α
    rw [resolution_σ_zero]
    exact hμ
  σ_last_q n := algQ_σ_last α hμ n

include hη hμ in
/-- **The totalized unit of a `T`-algebra is a weak equivalence.** -/
theorem isWeakEquivalence_unitT_of_algebra : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (unitT T M) :=
  ((split_augmented_cosimplicial_totalization (augmentedResolution T M)).2
    (algRightSplitting α hη hμ)).2.2

end Algebra

/-- Free algebras: `μ : T T X ⟶ T X`. -/
theorem isWeakEquivalence_unitT_free (X : SSet.{u}) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (unitT T (T.obj X)) :=
  isWeakEquivalence_unitT_of_algebra (T.μ.app X) (T.left_unit X) (T.assoc X).symm

/-- Products of two algebras. -/
theorem isWeakEquivalence_unitT_prod {M N : SSet.{u}} (α : T.obj M ⟶ M) (β : T.obj N ⟶ N)
    (hα : T.η.app M ≫ α = 𝟙 M) (hα' : T.μ.app M ≫ α = T.map α ≫ α)
    (hβ : T.η.app N ≫ β = 𝟙 N) (hβ' : T.μ.app N ≫ β = T.map β ≫ β) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (unitT T (M ⊗ N)) := by
  refine isWeakEquivalence_unitT_of_algebra (lift (T.map (fst M N) ≫ α) (T.map (snd M N) ≫ β))
    ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · have e : T.η.app (M ⊗ N) ≫ T.map (fst M N) = fst M N ≫ T.η.app M :=
        (T.η.naturality (fst M N)).symm
      rw [Category.assoc, lift_fst, ← Category.assoc, e, Category.assoc, hα, Category.comp_id]
      simp
    · have e : T.η.app (M ⊗ N) ≫ T.map (snd M N) = snd M N ≫ T.η.app N :=
        (T.η.naturality (snd M N)).symm
      rw [Category.assoc, lift_snd, ← Category.assoc, e, Category.assoc, hβ, Category.comp_id]
      simp
  · apply CartesianMonoidalCategory.hom_ext
    · have e1 : T.μ.app (M ⊗ N) ≫ T.map (fst M N) = T.map (T.map (fst M N)) ≫ T.μ.app M :=
        (T.μ.naturality (fst M N)).symm
      have e2 : T.map (lift (T.map (fst M N) ≫ α) (T.map (snd M N) ≫ β) ≫ fst M N) =
          T.map (T.map (fst M N)) ≫ T.map α := by rw [lift_fst, Functor.map_comp]
      rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← Category.assoc, e1,
        Category.assoc, hα']
      simp only [← Category.assoc, ← Functor.map_comp, lift_fst]
    · have e1 : T.μ.app (M ⊗ N) ≫ T.map (snd M N) = T.map (T.map (snd M N)) ≫ T.μ.app N :=
        (T.μ.naturality (snd M N)).symm
      have e2 : T.map (lift (T.map (fst M N) ≫ α) (T.map (snd M N) ≫ β) ≫ snd M N) =
          T.map (T.map (snd M N)) ≫ T.map β := by rw [lift_snd, Functor.map_comp]
      rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← Category.assoc, e1,
        Category.assoc, hβ']
      simp only [← Category.assoc, ← Functor.map_comp, lift_snd]

/-! ### Rows: left splittings -/

section Rows

variable {A : SSet.{u}} {Z : CosimplicialObject SSet.{u}}

/-- A coaugmentation pushed along a functor. -/
@[simps]
def mapCoaug (G : SSet.{u} ⥤ SSet.{u}) (ε : (CosimplicialObject.const SSet.{u}).obj A ⟶ Z) :
    (CosimplicialObject.const SSet.{u}).obj (G.obj A) ⟶ Z ⋙ G where
  app n := G.map (ε.app n)
  naturality x y f := by
    change 𝟙 (G.obj A) ≫ G.map (ε.app y) = G.map (ε.app x) ≫ G.map (Z.map f)
    rw [Category.id_comp, ← G.map_comp, ← ε.naturality f]
    simp

lemma Gmap_comp_id (G : SSet.{u} ⥤ SSet.{u}) {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (e : f ≫ g = 𝟙 X) : G.map f ≫ G.map g = 𝟙 _ := by
  rw [← G.map_comp, e, G.map_id]

lemma Gmap_comp_eq₂ (G : SSet.{u} ⥤ SSet.{u}) {X Y Y' W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ W}
    {f' : X ⟶ Y'} {g' : Y' ⟶ W} (e : f ≫ g = f' ≫ g') :
    G.map f ≫ G.map g = G.map f' ≫ G.map g' := by
  rw [← G.map_comp, e, G.map_comp]

/-- **Functors preserve left splittings.** -/
def mapLeftSplitting (G : SSet.{u} ⥤ SSet.{u})
    {ε : (CosimplicialObject.const SSet.{u}).obj A ⟶ Z} (s : LeftSplitting ε) :
    LeftSplitting (mapCoaug G ε) where
  q₀ := G.map s.q₀
  q n := G.map (s.q n)
  coaug_q₀ := Gmap_comp_id G s.coaug_q₀
  δ_zero_q n := Gmap_comp_id G (s.δ_zero_q n)
  δ_one_q_zero := Gmap_comp_eq₂ G s.δ_one_q_zero
  δ_succ_q n i := Gmap_comp_eq₂ G (s.δ_succ_q n i)
  σ_succ_q n i := Gmap_comp_eq₂ G (s.σ_succ_q n i)
  σ_zero_q₀ := Gmap_comp_eq₂ G s.σ_zero_q₀
  σ_zero_q n := Gmap_comp_eq₂ G (s.σ_zero_q n)

variable (ε : (CosimplicialObject.const SSet.{u}).obj A ⟶ Z)

/-- Row splitting data `ψ_{-1} : Z^0 ⟶ T S`, `ψ_n : Z^{n+1} ⟶ T Z^n`. -/
structure RowData where
  ψ₀ : Z.obj ⦋0⦌ ⟶ T.obj A
  ψ : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ T.obj (Z.obj ⦋n⦌)
  h1 : coaug ε 0 ≫ ψ₀ = T.η.app A
  h2 : ∀ n, Z.δ (0 : Fin (n + 2)) ≫ ψ n = T.η.app _
  h3 : Z.δ (1 : Fin 2) ≫ ψ 0 = ψ₀ ≫ T.map (coaug ε 0)
  h4 : ∀ n (i : Fin (n + 2)), Z.δ i.succ ≫ ψ (n + 1) = ψ n ≫ T.map (Z.δ i)
  h5 : ∀ n (i : Fin (n + 1)), Z.σ i.succ ≫ ψ n = ψ (n + 1) ≫ T.map (Z.σ i)
  h6 : Z.σ (0 : Fin 1) ≫ ψ₀ = ψ 0 ≫ T.map ψ₀ ≫ T.μ.app A
  h7 : ∀ n, Z.σ (0 : Fin (n + 2)) ≫ ψ n = ψ (n + 1) ≫ T.map (ψ n) ≫ T.μ.app _

variable {T ε}

lemma row_L1 {X Y : SSet.{u}} {f : X ⟶ Y} {ψ : Y ⟶ T.obj X} (e : f ≫ ψ = T.η.app X) :
    T.map f ≫ T.map ψ ≫ T.μ.app X = 𝟙 _ := by
  rw [← Category.assoc, ← Functor.map_comp, e]
  exact T.right_unit X

lemma row_L2 {X Y Y' V : SSet.{u}} {d : X ⟶ Y} {ψ : Y ⟶ T.obj V} {ψ' : X ⟶ T.obj Y'}
    {c : Y' ⟶ V} (e : d ≫ ψ = ψ' ≫ T.map c) :
    T.map d ≫ T.map ψ ≫ T.μ.app V = (T.map ψ' ≫ T.μ.app Y') ≫ T.map c := by
  rw [← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  exact T.μ.naturality c

lemma row_L3 {X Y V : SSet.{u}} {s : X ⟶ Y} {ψ' : Y ⟶ T.obj V} {ψ : X ⟶ T.obj Y}
    (e : s ≫ ψ' = ψ ≫ T.map ψ' ≫ T.μ.app V) :
    T.map s ≫ T.map ψ' ≫ T.μ.app V = (T.map ψ ≫ T.μ.app Y) ≫ (T.map ψ' ≫ T.μ.app V) := by
  rw [← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  rw [T.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  exact T.μ.naturality ψ'

/-- **The row splitting** `q = T ψ ≫ μ` of `T S ⟶ T Z^•`. -/
def RowData.leftSplitting (D : RowData T ε) : LeftSplitting (mapCoaug T.toFunctor ε) where
  q₀ := T.map D.ψ₀ ≫ T.μ.app A
  q n := T.map (D.ψ n) ≫ T.μ.app _
  coaug_q₀ := row_L1 D.h1
  δ_zero_q n := row_L1 (D.h2 n)
  δ_one_q_zero := row_L2 D.h3
  δ_succ_q n i := row_L2 (D.h4 n i)
  σ_succ_q n i := row_L2 (D.h5 n i)
  σ_zero_q₀ := row_L3 D.h6
  σ_zero_q n := row_L3 (D.h7 n)

end Rows

/-! ### The two instances of row data -/

/-- Row data of a resolution: `ψ = 𝟙`. -/
def resolutionRowData (X : SSet.{u}) : RowData T (augmentedResolution T X).hom where
  ψ₀ := 𝟙 _
  ψ _ := 𝟙 _
  h1 := by
    change (augmentedResolution T X).hom.app ⦋0⦌ ≫ 𝟙 _ = T.η.app X
    rw [Category.comp_id, augmentedResolution_hom_app_zero]
  h2 n := by
    change (resolution T X).δ (0 : Fin (n + 2)) ≫ 𝟙 _ = T.η.app (pw T (n + 1) X)
    rw [Category.comp_id, resolution_δ_zero]
  h3 := by
    change (resolution T X).δ (1 : Fin 2) ≫ 𝟙 _ =
      𝟙 _ ≫ T.map ((augmentedResolution T X).hom.app ⦋0⦌)
    rw [Category.comp_id, Category.id_comp, augmentedResolution_hom_app_zero,
      resolution_δ_one_zero]
    rfl
  h4 n i := by
    change (resolution T X).δ i.succ ≫ 𝟙 _ = 𝟙 _ ≫ T.map ((resolution T X).δ i)
    rw [Category.comp_id, Category.id_comp, resolution_δ_succ]
  h5 n i := by
    change (resolution T X).σ i.succ ≫ 𝟙 _ = 𝟙 _ ≫ T.map ((resolution T X).σ i)
    rw [Category.comp_id, Category.id_comp, resolution_σ_succ]
  h6 := by
    change (resolution T X).σ (0 : Fin 1) ≫ 𝟙 _ = 𝟙 _ ≫ T.map (𝟙 _) ≫ T.μ.app X
    rw [Category.comp_id, Category.id_comp, T.map_id, Category.id_comp, resolution_σ_zero]
  h7 n := by
    change (resolution T X).σ (0 : Fin (n + 2)) ≫ 𝟙 _ =
      𝟙 _ ≫ T.map (𝟙 _) ≫ T.μ.app (pw T (n + 1) X)
    rw [Category.comp_id, Category.id_comp, T.map_id, Category.id_comp, resolution_σ_zero]

section Product

variable [T.toFunctor.LaxMonoidal] [NatTrans.IsMonoidal T.η] [NatTrans.IsMonoidal T.μ]

/-- Row data of a product of two resolutions: `ψ = m`, the lax monoidal structure. -/
def productRowData (X Y : SSet.{u}) :
    RowData T (augTensor (augmentedResolution T X) (augmentedResolution T Y)).hom where
  ψ₀ := pm T X Y
  ψ n := pm T (pw T (n + 1) X) (pw T (n + 1) Y)
  h1 := by
    change ((augmentedResolution T X).hom.app ⦋0⦌ ⊗ₘ (augmentedResolution T Y).hom.app ⦋0⦌) ≫
      pm T X Y = _
    rw [augmentedResolution_hom_app_zero, augmentedResolution_hom_app_zero]
    exact eta_tensor T X Y
  h2 n := by
    change ((resolution T X).δ (0 : Fin (n + 2)) ⊗ₘ (resolution T Y).δ (0 : Fin (n + 2))) ≫
      pm T _ _ = T.η.app _
    rw [resolution_δ_zero, resolution_δ_zero]
    exact eta_tensor T _ _
  h3 := by
    change ((resolution T X).δ (1 : Fin 2) ⊗ₘ (resolution T Y).δ (1 : Fin 2)) ≫ pm T _ _ =
      pm T X Y ≫ T.map ((augmentedResolution T X).hom.app ⦋0⦌ ⊗ₘ
        (augmentedResolution T Y).hom.app ⦋0⦌)
    rw [resolution_δ_one_zero, resolution_δ_one_zero, augmentedResolution_hom_app_zero,
      augmentedResolution_hom_app_zero]
    exact pm_natural T _ _
  h4 n i := by
    change ((resolution T X).δ i.succ ⊗ₘ (resolution T Y).δ i.succ) ≫ pm T _ _ =
      pm T _ _ ≫ T.map ((resolution T X).δ i ⊗ₘ (resolution T Y).δ i)
    rw [resolution_δ_succ, resolution_δ_succ]
    exact pm_natural T _ _
  h5 n i := by
    change ((resolution T X).σ i.succ ⊗ₘ (resolution T Y).σ i.succ) ≫ pm T _ _ =
      pm T _ _ ≫ T.map ((resolution T X).σ i ⊗ₘ (resolution T Y).σ i)
    rw [resolution_σ_succ, resolution_σ_succ]
    exact pm_natural T _ _
  h6 := by
    change ((resolution T X).σ (0 : Fin 1) ⊗ₘ (resolution T Y).σ (0 : Fin 1)) ≫ pm T _ _ =
      pm T _ _ ≫ T.map (pm T X Y) ≫ T.μ.app _
    rw [resolution_σ_zero, resolution_σ_zero]
    exact mu_tensor T X Y
  h7 n := by
    change ((resolution T X).σ (0 : Fin (n + 2)) ⊗ₘ (resolution T Y).σ (0 : Fin (n + 2))) ≫
      pm T _ _ = pm T _ _ ≫ T.map (pm T _ _) ≫ T.μ.app _
    rw [resolution_σ_zero, resolution_σ_zero]
    exact mu_tensor T _ _

end Product

end StableAdams.ArithmeticFractureSquare.AffineProducts
