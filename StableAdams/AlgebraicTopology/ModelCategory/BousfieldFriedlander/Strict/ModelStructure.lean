module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TrivialCofibration
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict model structure on sequential spectra

The strict classes (level weak
equivalences, level fibrations and strict cofibrations) form a
model structure on sequential spectra with both factorizations functorial; its fibrations and weak
equivalences are the level classes, it is left and right proper, and both weak factorization
systems have their full lifting characterizations.

* Lifting (`hasLiftingProperty_of_lam`): degree by degree, a filler of the pointed lifting
  problem `λ_n(i)` against `p_n`, whose top arrow glues the given `E_n → X_n` and the previous
  lift followed by the structure map of `X`.
* Factorization (`Fact.factorization`): `Z₀` factors `E₀ → F₀`, and `Z_{n+1}` factors
  `E_{n+1} ⊔_{Σ E_n} Σ Z_n → F_{n+1}` by the chosen functorial pointed factorization; the
  inclusion of `Σ Z_n` is the structure map. Functoriality on squares by `mapZ`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel

open PtSSet Spectrum PointedSimplicialSetModel.PointedModel DegreewiseHammockComparison.StrictDet

/-! ### Lifting, degree by degree -/

section Lifting

variable {A B X Y : Spectrum.{u}} {i : A ⟶ B} {p : X ⟶ Y} {t : A ⟶ X} {b : B ⟶ Y}
  (sq : CommSq t i p b) (h : ∀ n, HasLiftingProperty (lam i n).hom (p.f n))

include sq in
lemma sq_level (n : ℕ) : t.f n ≫ p.f n = i.f n ≫ b.f n := by
  have := sq.w; rw [Spectrum.hom_ext_iff] at this; exact this n

/-- The top arrow `E_{n+1} ⊔_{Σ E_n} Σ B_n → X_{n+1}` from a lift `l` in degree `n`. -/
noncomputable def topMap (n : ℕ) (l : B.E n ⟶ X.E n) (hl : i.f n ≫ l = t.f n) :
    latchingObj i n ⟶ X.E (n + 1) :=
  pushout.desc (t.f (n + 1)) (smashMap (𝟙 ptCircle) l ≫ X.σ n) (by
    rw [t.comm, ← Category.assoc, smashMap_id_comp, hl])

include sq in
lemma topMap_comm (n : ℕ) (l : B.E n ⟶ X.E n) (hl : i.f n ≫ l = t.f n) (hl' : l ≫ p.f n = b.f n) :
    topMap n l hl ≫ p.f (n + 1) = latchingMap i n ≫ b.f (n + 1) := by
  refine pushout.hom_ext (f := A.σ n) (g := smashMap (𝟙 ptCircle) (i.f n)) ?_ ?_
  · rw [topMap]; erw [pushout.inl_desc_assoc, inl_latchingMap_assoc, sq_level sq]
  · rw [topMap]; erw [pushout.inr_desc_assoc, inr_latchingMap_assoc, Category.assoc, p.comm,
      ← Category.assoc, smashMap_id_comp, hl', b.comm]

include sq h in
/-- The lifts in all degrees. -/
noncomputable def lifts : ∀ n, {l : B.E n ⟶ X.E n // i.f n ≫ l = t.f n ∧ l ≫ p.f n = b.f n}
  | 0 =>
    have : HasLiftingProperty (i.f 0) (p.f 0) := h 0
    let s : CommSq (t.f 0) (i.f 0) (p.f 0) (b.f 0) := ⟨sq_level sq 0⟩
    ⟨s.lift, s.fac_left, s.fac_right⟩
  | n + 1 =>
    have : HasLiftingProperty (latchingMap i n) (p.f (n + 1)) := h (n + 1)
    let l := lifts n
    let s : CommSq (topMap n l.1 l.2.1) (latchingMap i n) (p.f (n + 1)) (b.f (n + 1)) :=
      ⟨topMap_comm sq n l.1 l.2.1 l.2.2⟩
    ⟨s.lift, by rw [← inl_latchingMap i n]; erw [Category.assoc, s.fac_left, topMap, pushout.inl_desc],
      s.fac_right⟩

lemma lifts_succ_comm (n : ℕ) :
    B.σ n ≫ (lifts sq h (n + 1)).1 = smashMap (𝟙 ptCircle) (lifts sq h n).1 ≫ X.σ n := by
  have : HasLiftingProperty (latchingMap i n) (p.f (n + 1)) := h (n + 1)
  dsimp only [lifts]
  rw [← inr_latchingMap i n]; erw [Category.assoc, CommSq.fac_left, topMap, pushout.inr_desc]

/-- The glued lift. -/
noncomputable def lift : B ⟶ X where
  f n := (lifts sq h n).1
  comm n := lifts_succ_comm sq h n

end Lifting

/-- **Degree-by-degree lifting.** If every `λ_n(i)` lifts against `p_n`, then `i` lifts against
`p`. -/
theorem hasLiftingProperty_of_lam {A B X Y : Spectrum.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (h : ∀ n, HasLiftingProperty (lam i n).hom (p.f n)) : HasLiftingProperty i p :=
  ⟨fun {_ _} sq => ⟨⟨⟨lift sq h, Spectrum.hom_ext (fun n => (lifts sq h n).2.1),
    Spectrum.hom_ext (fun n => (lifts sq h n).2.2)⟩⟩⟩⟩

/-! ### Functorial factorization, degree by degree -/

namespace Fact

variable {L Q : MorphismProperty PtSSet.{u}} (ffd : FunctorialFactorizationData L Q)

/-- A factorization of `f_n`. -/
structure FStage {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ) where
  Z : PtSSet.{u}
  i : E.E n ⟶ Z
  p : Z ⟶ F.E n
  fac : i ≫ p = f.f n

variable {E F : Spectrum.{u}} {f : E ⟶ F}

/-- The map `E_{n+1} ⊔_{Σ E_n} Σ Z_n → F_{n+1}`. -/
noncomputable def amap {n : ℕ} (S : FStage f n) :
    pushout (E.σ n) (smashMap (𝟙 ptCircle) S.i) ⟶ F.E (n + 1) :=
  pushout.desc (f.f (n + 1)) (smashMap (𝟙 ptCircle) S.p ≫ F.σ n) (by
    rw [f.comm, ← Category.assoc, smashMap_id_comp, S.fac])

@[reassoc (attr := simp)]
lemma inl_amap {n : ℕ} (S : FStage f n) : pushout.inl _ _ ≫ amap S = f.f (n + 1) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_amap {n : ℕ} (S : FStage f n) :
    pushout.inr _ _ ≫ amap S = smashMap (𝟙 ptCircle) S.p ≫ F.σ n :=
  pushout.inr_desc _ _ _

/-- The chosen factorization of `amap`. -/
noncomputable abbrev fd {n : ℕ} (S : FStage f n) := ffd.factorizationData (amap S)

/-- The next stage: factor `amap` by the chosen factorization. -/
noncomputable def next {n : ℕ} (S : FStage f n) : FStage f (n + 1) where
  Z := (fd ffd S).Z
  i := pushout.inl _ _ ≫ (fd ffd S).i
  p := (fd ffd S).p
  fac := by rw [Category.assoc, (fd ffd S).fac, inl_amap]

variable (f) in
/-- All stages. -/
noncomputable def stage : ∀ n, FStage f n
  | 0 => ⟨(ffd.factorizationData (f.f 0)).Z, (ffd.factorizationData (f.f 0)).i,
      (ffd.factorizationData (f.f 0)).p, (ffd.factorizationData (f.f 0)).fac⟩
  | n + 1 => next ffd (stage n)

variable (f) in
/-- The middle spectrum: structure maps the inclusions of `Σ Z_n`. -/
noncomputable def Zs : Spectrum.{u} where
  E n := (stage ffd f n).Z
  σ n := pushout.inr _ _ ≫ (fd ffd (stage ffd f n)).i

variable (f) in
/-- The left map `E → Z`. -/
noncomputable def is : E ⟶ Zs ffd f where
  f n := (stage ffd f n).i
  comm n := by
    change E.σ n ≫ pushout.inl _ _ ≫ _ = _ ≫ pushout.inr _ _ ≫ _
    erw [pushout.condition_assoc]
    rfl

variable (f) in
/-- The right map `Z → F`. -/
noncomputable def ps : Zs ffd f ⟶ F where
  f n := (stage ffd f n).p
  comm n := by
    change (pushout.inr _ _ ≫ (fd ffd (stage ffd f n)).i) ≫ (fd ffd (stage ffd f n)).p = _
    rw [Category.assoc, (fd ffd _).fac, inr_amap]
    rfl

lemma is_ps : is ffd f ≫ ps ffd f = f := Spectrum.hom_ext fun n => (stage ffd f n).fac

/-- `λ_{n+1}(i)` is the chosen left factor. -/
lemma latchingMap_is (n : ℕ) :
    latchingMap (is ffd f) n = (fd ffd (stage ffd f n)).i := by
  refine pushout.hom_ext (f := E.σ n) (g := smashMap (𝟙 ptCircle) ((is ffd f).f n)) ?_ ?_
  · erw [inl_latchingMap]; rfl
  · erw [inr_latchingMap]; rfl

lemma lam_is_mem (n : ℕ) : L (lam (is ffd f) n).hom := by
  cases n with
  | zero => exact (ffd.factorizationData _).hi
  | succ n =>
    change L (latchingMap (is ffd f) n)
    rw [latchingMap_is]
    exact (fd ffd _).hi

lemma ps_mem (n : ℕ) : Q ((ps ffd f).f n) := by
  cases n with
  | zero => exact (ffd.factorizationData _).hp
  | succ n => exact (fd ffd _).hp

/-! #### Functoriality -/

lemma smashMap_id_id (A : PtSSet.{u}) : smashMap (𝟙 ptCircle) (𝟙 A) = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

variable {E' F' : Spectrum.{u}} {f' : E' ⟶ F'} {u : E ⟶ E'} {v : F ⟶ F'}

/-- A map of stages over a square `(u, v)`. -/
structure SMap {n : ℕ} (S : FStage f n) (S' : FStage f' n) (u : E ⟶ E') (v : F ⟶ F') where
  θ : S.Z ⟶ S'.Z
  wi : S.i ≫ θ = u.f n ≫ S'.i
  wp : θ ≫ S'.p = S.p ≫ v.f n

/-- The induced map of the pushouts `E_{n+1} ⊔ Σ Z_n`. -/
noncomputable def Lmap {n : ℕ} {S : FStage f n} {S' : FStage f' n} (T : SMap S S' u v) :
    pushout (E.σ n) (smashMap (𝟙 ptCircle) S.i) ⟶ pushout (E'.σ n) (smashMap (𝟙 ptCircle) S'.i) :=
  pushout.desc (u.f (n + 1) ≫ pushout.inl _ _) (smashMap (𝟙 ptCircle) T.θ ≫ pushout.inr _ _) (by
    rw [reassoc_of% (u.comm n), pushout.condition, ← Category.assoc, ← Category.assoc,
      smashMap_id_comp, smashMap_id_comp, T.wi])

@[reassoc (attr := simp)]
lemma inl_Lmap {n : ℕ} {S : FStage f n} {S' : FStage f' n} (T : SMap S S' u v) :
    pushout.inl _ _ ≫ Lmap T = u.f (n + 1) ≫ pushout.inl _ _ := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_Lmap {n : ℕ} {S : FStage f n} {S' : FStage f' n} (T : SMap S S' u v) :
    pushout.inr _ _ ≫ Lmap T = smashMap (𝟙 ptCircle) T.θ ≫ pushout.inr _ _ := pushout.inr_desc _ _ _

variable (w : u ≫ f' = f ≫ v)

include w in
lemma w_level (n : ℕ) : u.f n ≫ f'.f n = f.f n ≫ v.f n := by
  have := w; rw [Spectrum.hom_ext_iff] at this; exact this n

include w in
lemma Lmap_sq {n : ℕ} {S : FStage f n} {S' : FStage f' n} (T : SMap S S' u v) :
    Lmap T ≫ amap S' = amap S ≫ v.f (n + 1) := by
  refine pushout.hom_ext ?_ ?_
  · rw [inl_Lmap_assoc, inl_amap, inl_amap_assoc, w_level w]
  · rw [inr_Lmap_assoc, inr_amap, inr_amap_assoc, v.comm, ← Category.assoc, smashMap_id_comp, T.wp,
      ← smashMap_id_comp, Category.assoc]

/-- The square `amap S → amap S'`. -/
noncomputable def Lsq {n : ℕ} {S : FStage f n} {S' : FStage f' n} (T : SMap S S' u v) :
    CategoryTheory.Arrow.mk (amap S) ⟶ CategoryTheory.Arrow.mk (amap S') :=
  CategoryTheory.Arrow.homMk (Lmap T) (v.f (n + 1)) (Lmap_sq w T)

/-- The square `f₀ → f'₀`. -/
noncomputable def sq0 : CategoryTheory.Arrow.mk (f.f 0) ⟶ CategoryTheory.Arrow.mk (f'.f 0) :=
  CategoryTheory.Arrow.homMk (u.f 0) (v.f 0) (w_level w 0)

variable (f f') in
/-- The stage maps over a square, at every level. -/
noncomputable def smaps : ∀ n, SMap (stage ffd f n) (stage ffd f' n) u v
  | 0 => ⟨ffd.mapZ (sq0 w), ffd.i_mapZ _, ffd.mapZ_p _⟩
  | n + 1 => ⟨ffd.mapZ (Lsq w (smaps n)), by
      change (pushout.inl _ _ ≫ (fd ffd _).i) ≫ ffd.mapZ _ = _ ≫ pushout.inl _ _ ≫ (fd ffd _).i
      rw [Category.assoc, ffd.i_mapZ]
      exact inl_Lmap_assoc _ _, ffd.mapZ_p _⟩

/-- The induced map of middle spectra. -/
noncomputable def θs : Zs ffd f ⟶ Zs ffd f' where
  f n := (smaps ffd f f' w n).θ
  comm n := by
    change (pushout.inr _ _ ≫ (fd ffd _).i) ≫ ffd.mapZ (Lsq w (smaps ffd f f' w n)) =
      _ ≫ pushout.inr _ _ ≫ (fd ffd _).i
    rw [Category.assoc, ffd.i_mapZ]
    exact inr_Lmap_assoc _ _

lemma is_θs : u ≫ is ffd f' = is ffd f ≫ θs ffd w :=
  Spectrum.hom_ext fun n => ((smaps ffd f f' w n).wi).symm

lemma θs_ps : θs ffd w ≫ ps ffd f' = ps ffd f ≫ v :=
  Spectrum.hom_ext fun n => (smaps ffd f f' w n).wp

lemma smaps_id (w : 𝟙 E ≫ f = f ≫ 𝟙 F) : ∀ n, (smaps ffd f f w n).θ = 𝟙 _
  | 0 => by
    change ffd.mapZ (sq0 w) = _
    rw [show sq0 w = 𝟙 _ from by ext <;> rfl, ffd.mapZ_id]
    rfl
  | n + 1 => by
    have ih := smaps_id w n
    have hsq : Lsq w (smaps ffd f f w n) = 𝟙 _ := by
      refine CategoryTheory.Arrow.hom_ext _ _ ?_ rfl
      refine pushout.hom_ext ?_ ?_
      · change pushout.inl _ _ ≫ Lmap _ = pushout.inl _ _ ≫ 𝟙 _
        rw [inl_Lmap]; simp
      · change pushout.inr _ _ ≫ Lmap _ = pushout.inr _ _ ≫ 𝟙 _
        rw [inr_Lmap, ih, smashMap_id_id]; simp
    change ffd.mapZ (Lsq w (smaps ffd f f w n)) = _
    rw [hsq, ffd.mapZ_id]
    rfl

lemma smaps_comp {E'' F'' : Spectrum.{u}} {f'' : E'' ⟶ F''} {u' : E' ⟶ E''} {v' : F' ⟶ F''}
    (w' : u' ≫ f'' = f' ≫ v') (w'' : (u ≫ u') ≫ f'' = f ≫ (v ≫ v')) :
    ∀ n, (smaps ffd f f'' w'' n).θ = (smaps ffd f f' w n).θ ≫ (smaps ffd f' f'' w' n).θ
  | 0 => by
    change ffd.mapZ (sq0 w'') = ffd.mapZ (sq0 w) ≫ ffd.mapZ (sq0 w')
    rw [← ffd.mapZ_comp]
    ext
    rfl
  | n + 1 => by
    have ih := smaps_comp w' w'' n
    change ffd.mapZ (Lsq w'' _) = ffd.mapZ (Lsq w _) ≫ ffd.mapZ (Lsq w' _)
    rw [← ffd.mapZ_comp]
    congr 1
    refine CategoryTheory.Arrow.hom_ext _ _ ?_ rfl
    refine pushout.hom_ext ?_ ?_
    · change pushout.inl _ _ ≫ Lmap _ = pushout.inl _ _ ≫ Lmap _ ≫ Lmap _
      rw [inl_Lmap, inl_Lmap_assoc, inl_Lmap]; simp
    · change pushout.inr _ _ ≫ Lmap _ = pushout.inr _ _ ≫ Lmap _ ≫ Lmap _
      rw [inr_Lmap, inr_Lmap_assoc, inr_Lmap, ih, ← smashMap_id_comp]; simp

/-- **The functorial strict factorization.** -/
noncomputable def factorization :
    FunctorialFactorizationData (fun _ _ (g : _ ⟶ _) => ∀ n, L (lam g n).hom)
      (fun _ _ (g : _ ⟶ _) => ∀ n, Q (Spectrum.Hom.f g n) : MorphismProperty Spectrum.{u}) where
  Z :=
    { obj := fun g => Zs ffd g.hom
      map := fun φ => θs ffd (CategoryTheory.Arrow.w φ)
      map_id := fun g => Spectrum.hom_ext fun n => smaps_id ffd (CategoryTheory.Arrow.w (𝟙 g)) n
      map_comp := fun φ ψ => Spectrum.hom_ext fun n =>
        smaps_comp ffd (CategoryTheory.Arrow.w φ) (CategoryTheory.Arrow.w ψ) (CategoryTheory.Arrow.w (φ ≫ ψ)) n }
  i :=
    { app := fun g => is ffd g.hom
      naturality := fun _ _ φ => is_θs ffd (CategoryTheory.Arrow.w φ) }
  p :=
    { app := fun g => ps ffd g.hom
      naturality := fun _ _ φ => θs_ps ffd (CategoryTheory.Arrow.w φ) }
  fac := by
    ext g : 2
    exact is_ps ffd
  hi g := lam_is_mem ffd
  hp g := ps_mem ffd

end Fact

/-! ### The strict model structure -/

section Model

attribute [local instance] KanQuillen.modelCategory PointedSimplicialSetModel.PointedModel.modelCategory

/-- Strict weak equivalences: level weak equivalences. -/
def strictW : MorphismProperty Spectrum.{u} := fun _ _ f => IsLevelWeakEquivalence f
/-- Strict fibrations: level fibrations. -/
def strictFib : MorphismProperty Spectrum.{u} := fun _ _ f => IsLevelFibration f
/-- Strict cofibrations. -/
def strictCof : MorphismProperty Spectrum.{u} := fun _ _ f => IsStrictCofibration f

/-- The weak equivalences of the strict model. -/
@[instance_reducible]
def categoryWithWeakEquivalences : CategoryWithWeakEquivalences Spectrum.{u} := ⟨strictW⟩
/-- The fibrations of the strict model. -/
@[instance_reducible]
def categoryWithFibrations : CategoryWithFibrations Spectrum.{u} := ⟨strictFib⟩
/-- The cofibrations of the strict model. -/
@[instance_reducible]
def categoryWithCofibrations : CategoryWithCofibrations Spectrum.{u} := ⟨strictCof⟩

attribute [local instance] categoryWithWeakEquivalences categoryWithFibrations
  categoryWithCofibrations

lemma cof_lam_iff {E F : Spectrum.{u}} (f : E ⟶ F) :
    cofibrations Spectrum.{u} f ↔ ∀ n, cofibrations PtSSet.{u} (lam f n).hom := by
  change IsStrictCofibration f ↔ _
  refine ⟨fun h n => ?_, fun h => ⟨?_, fun n => ?_⟩⟩
  · cases n with
    | zero => exact (cofP_iff _).2 ((mono_toSSet_iff _).2 h.1)
    | succ n => exact (cofP_iff _).2 ((mono_toSSet_iff _).2 (h.2 n))
  · exact (mono_toSSet_iff _).1 ((cofP_iff _).1 (h 0))
  · exact (mono_toSSet_iff _).1 ((cofP_iff _).1 (h (n + 1)))

lemma trivCof_lam_iff {E F : Spectrum.{u}} (f : E ⟶ F) :
    trivialCofibrations Spectrum.{u} f ↔ ∀ n, trivialCofibrations PtSSet.{u} (lam f n).hom := by
  change IsStrictCofibration f ∧ IsLevelWeakEquivalence f ↔ _
  rw [isStrictCofibration_and_isLevelWeakEquivalence_iff]
  exact forall_congr' fun n => (trivialCofibrations_iff _).symm

lemma fib_iff {E F : Spectrum.{u}} (f : E ⟶ F) :
    fibrations Spectrum.{u} f ↔ ∀ n, fibrations PtSSet.{u} (f.f n) := Iff.rfl

lemma weq_iff {E F : Spectrum.{u}} (f : E ⟶ F) :
    weakEquivalences Spectrum.{u} f ↔ ∀ n, weakEquivalences PtSSet.{u} (f.f n) := Iff.rfl

lemma trivFib_iff {E F : Spectrum.{u}} (f : E ⟶ F) :
    trivialFibrations Spectrum.{u} f ↔ ∀ n, trivialFibrations PtSSet.{u} (f.f n) :=
  ⟨fun h n => ⟨h.1 n, h.2 n⟩, fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩⟩

/-- Lifting for the first pair. -/
lemma lift_cof_trivFib {A B X Y : Spectrum.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : cofibrations Spectrum.{u} i) (hp : trivialFibrations Spectrum.{u} p) :
    HasLiftingProperty i p :=
  hasLiftingProperty_of_lam i p fun n =>
    hasLiftingProperty_of_wfs _ _ ((cof_lam_iff i).1 hi n) ((trivFib_iff p).1 hp n)

/-- Lifting for the second pair. -/
lemma lift_trivCof_fib {A B X Y : Spectrum.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : trivialCofibrations Spectrum.{u} i) (hp : fibrations Spectrum.{u} p) :
    HasLiftingProperty i p :=
  hasLiftingProperty_of_lam i p fun n =>
    hasLiftingProperty_of_wfs _ _ ((trivCof_lam_iff i).1 hi n) ((fib_iff p).1 hp n)

/-- The chosen functorial pointed (cofibration, trivial fibration) factorization. -/
noncomputable def ptFact₁ :
    FunctorialFactorizationData (cofibrations PtSSet.{u}) (trivialFibrations PtSSet.{u}) :=
  (functorialFactorizationCofTrivFib
    (functorialFactorizationData (cofibrations SSet.{u}) (trivialFibrations SSet.{u}))).ofLE
    (fun _ _ _ h => h) (fun _ _ _ h => h)

/-- The chosen functorial pointed (trivial cofibration, fibration) factorization. -/
noncomputable def ptFact₂ :
    FunctorialFactorizationData (trivialCofibrations PtSSet.{u}) (fibrations PtSSet.{u}) :=
  (functorialFactorizationTrivCofFib
    (functorialFactorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}))).ofLE
    (fun _ _ _ h => h) (fun _ _ _ h => h)

/-- **The functorial (strict cofibration, level trivial fibration) factorization.** -/
noncomputable def strictFact₁ :
    FunctorialFactorizationData (cofibrations Spectrum.{u}) (trivialFibrations Spectrum.{u}) :=
  (Fact.factorization ptFact₁).ofLE (fun _ _ g h => (cof_lam_iff g).2 h)
    (fun _ _ g h => (trivFib_iff g).2 h)

/-- **The functorial (strict trivial cofibration, level fibration) factorization.** -/
noncomputable def strictFact₂ :
    FunctorialFactorizationData (trivialCofibrations Spectrum.{u}) (fibrations Spectrum.{u}) :=
  (Fact.factorization ptFact₂).ofLE (fun _ _ g h => (trivCof_lam_iff g).2 h)
    (fun _ _ g h => (fib_iff g).2 h)

instance : HasFactorization (cofibrations Spectrum.{u}) (trivialFibrations Spectrum.{u}) :=
  ⟨fun g => ⟨strictFact₁.factorizationData g⟩⟩

instance : HasFactorization (trivialCofibrations Spectrum.{u}) (fibrations Spectrum.{u}) :=
  ⟨fun g => ⟨strictFact₂.factorizationData g⟩⟩

instance : (weakEquivalences Spectrum.{u}).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := (isLevelWeakEquivalence_twoOutOfThree f g).1 hf hg
  of_postcomp f g hg hfg := (isLevelWeakEquivalence_twoOutOfThree f g).2.1 hg hfg
  of_precomp f g hf hfg := (isLevelWeakEquivalence_twoOutOfThree f g).2.2 hf hfg

instance : (cofibrations Spectrum.{u}).IsStableUnderRetracts :=
  ⟨fun R h => isStrictCofibration_of_retract R h⟩

instance : (fibrations Spectrum.{u}).IsStableUnderRetracts :=
  ⟨fun R h => isLevelFibration_of_retract R h⟩

instance : (weakEquivalences Spectrum.{u}).IsStableUnderRetracts :=
  ⟨fun R h => isLevelWeakEquivalence_of_retract R h⟩

instance : (trivialCofibrations Spectrum.{u}).IsStableUnderRetracts :=
  ⟨fun R h => ⟨isStrictCofibration_of_retract R h.1, isLevelWeakEquivalence_of_retract R h.2⟩⟩

instance : (trivialFibrations Spectrum.{u}).IsStableUnderRetracts :=
  ⟨fun R h => ⟨isLevelFibration_of_retract R h.1, isLevelWeakEquivalence_of_retract R h.2⟩⟩

instance : IsWeakFactorizationSystem (cofibrations Spectrum.{u}) (trivialFibrations Spectrum.{u}) :=
  IsWeakFactorizationSystem.mk' _ _ fun i p hi hp => lift_cof_trivFib i p hi hp

instance : IsWeakFactorizationSystem (trivialCofibrations Spectrum.{u}) (fibrations Spectrum.{u}) :=
  IsWeakFactorizationSystem.mk' _ _ fun i p hi hp => lift_trivCof_fib i p hi hp

instance : HasFiniteLimits Spectrum.{u} := hasFiniteLimits_of_hasLimitsOfSize _
instance : HasFiniteColimits Spectrum.{u} := hasFiniteColimits_of_hasColimitsOfSize _

/-- **The strict model structure on sequential spectra.** -/
@[instance_reducible]
noncomputable def strictModel : ModelCategory Spectrum.{u} := ModelCategory.mk' Spectrum.{u}

attribute [local instance] strictModel

/-- **The strict model is left proper**: pushouts are levelwise and strict cofibrations are
levelwise monomorphisms. -/
theorem isLeftProper : ProperModelDerivedPullback.IsLeftProper Spectrum.{u} where
  weakEquivalence_of_isPushout {A B X P t l r b} h ht hl := by
    rw [weakEquivalence_iff] at ht ⊢
    rw [cofibration_iff] at hl
    intro n
    have h' := h.map (level n)
    have : WeakEquivalence (t.f n) := (weakEquivalence_iff _).2 (ht n)
    have : Cofibration (l.f n) := (cofibration_iff _).2
      ((cofP_iff _).2 ((mono_toSSet_iff _).2 (IsStrictCofibration.mono_f hl n)))
    exact (weakEquivalence_iff _).1
      (PointedSimplicialSetModel.PointedModel.isLeftProper.weakEquivalence_of_isPushout (t := t.f n) (l := l.f n) h')

/-- **The strict model is right proper**: pullbacks and level fibrations are levelwise. -/
theorem isRightProper : ProperModelDerivedPullback.IsRightProper Spectrum.{u} where
  weakEquivalence_of_isPullback {P X Y B fst snd f g} h hf hg := by
    rw [weakEquivalence_iff] at hf ⊢
    rw [fibration_iff] at hg
    intro n
    have h' := h.map (level n)
    have : WeakEquivalence (f.f n) := (weakEquivalence_iff _).2 (hf n)
    have : Fibration (g.f n) := (fibration_iff _).2 (hg n)
    exact (weakEquivalence_iff _).1
      (PointedSimplicialSetModel.PointedModel.isRightProper.weakEquivalence_of_isPullback (f := f.f n) (g := g.f n) h')

end Model

end StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel
