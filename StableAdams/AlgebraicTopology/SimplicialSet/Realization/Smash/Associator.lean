module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseMonoidal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization–smash homeomorphism respects associativity

Under the iterated realization homeomorphisms
`|(X ∧ Y) ∧ Z| ≃ₜ (|X| ∧ |Y|) ∧ |Z|` and `|X ∧ (Y ∧ Z)| ≃ₜ |X| ∧ (|Y| ∧ |Z|)`, the realized
simplicial associator `[[x, y], z] ↦ [x, [y, z]]` is the topological associator
`[[a, b], c] ↦ [a, [b, c]]` (`realizationSmash_assoc`). Consequently the topological associator of
realized smash products is a homeomorphism.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

open RealizationPiZero ProdSimplex

section TopMaps

variable {A B A' B' C : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B'] [TopologicalSpace C]

/-- The product map on kifications. -/
def kMap (f : C(A, A')) (g : C(B, B')) (p : KSpace (A × B)) : KSpace (A' × B') :=
  Prod.map f g (show A × B from p)

lemma continuous_kMap (f : C(A, A')) (g : C(B, B')) : Continuous (kMap f g) := by
  refine continuous_from_compactlyGenerated (X := A × B) _ fun S h => ?_
  exact continuous_toKSpace_compHaus S ⟨_, (f.continuous.prodMap g.continuous).comp h.continuous⟩

/-- Functoriality of the topological smash product. -/
def TopSmash.map {a₀ : A} {b₀ : B} {a₀' : A'} {b₀' : B'} (f : C(A, A')) (g : C(B, B'))
    (hf : f a₀ = a₀') (hg : g b₀ = b₀') : TopSmash a₀ b₀ → TopSmash a₀' b₀' :=
  Quot.map (kMap f g) fun p q ⟨hp, hq⟩ => by
    refine ⟨?_, ?_⟩
    · rcases hp with h | h
      · exact Or.inl (by change f (show A × B from p).1 = a₀'; rw [h, hf])
      · exact Or.inr (by change g (show A × B from p).2 = b₀'; rw [h, hg])
    · rcases hq with h | h
      · exact Or.inl (by change f (show A × B from q).1 = a₀'; rw [h, hf])
      · exact Or.inr (by change g (show A × B from q).2 = b₀'; rw [h, hg])

lemma TopSmash.map_mk {a₀ : A} {b₀ : B} {a₀' : A'} {b₀' : B'} (f : C(A, A')) (g : C(B, B'))
    (hf : f a₀ = a₀') (hg : g b₀ = b₀') (p : KSpace (A × B)) :
    TopSmash.map f g hf hg (TopSmash.mk p) = TopSmash.mk (kMap f g p) := rfl

lemma TopSmash.continuous_map {a₀ : A} {b₀ : B} {a₀' : A'} {b₀' : B'} (f : C(A, A'))
    (g : C(B, B')) (hf : f a₀ = a₀') (hg : g b₀ = b₀') : Continuous (TopSmash.map f g hf hg) :=
  continuous_quot_lift _ (TopSmash.continuous_mk.comp (continuous_kMap f g))

/-- The pair `(a, b)` in the kification. -/
abbrev kPair (a : A) (b : B) : KSpace (A × B) := (a, b)

lemma TopSmash.mk_eq_of_wedge {a₀ : A} {b₀ : B} {p q : KSpace (A × B)}
    (hp : (show A × B from p).1 = a₀ ∨ (show A × B from p).2 = b₀)
    (hq : (show A × B from q).1 = a₀ ∨ (show A × B from q).2 = b₀) :
    (TopSmash.mk p : TopSmash a₀ b₀) = TopSmash.mk q :=
  Quot.sound ⟨hp, hq⟩

/-- `TopSmash` of homeomorphisms is a homeomorphism. -/
def TopSmash.mapHomeo {a₀ : A} {b₀ : B} {a₀' : A'} {b₀' : B'} (e : A ≃ₜ A') (e' : B ≃ₜ B')
    (he : e a₀ = a₀') (he' : e' b₀ = b₀') : TopSmash a₀ b₀ ≃ₜ TopSmash a₀' b₀' where
  toFun := TopSmash.map (e : C(A, A')) (e' : C(B, B')) he he'
  invFun := TopSmash.map (e.symm : C(A', A)) (e'.symm : C(B', B))
    (by rw [← he]; exact e.symm_apply_apply a₀) (by rw [← he']; exact e'.symm_apply_apply b₀)
  left_inv t := by
    induction t using Quot.ind with | mk p => ?_
    change TopSmash.mk (kMap _ _ (kMap _ _ p)) = TopSmash.mk p
    congr 1
    change (e.symm (e (show A × B from p).1), e'.symm (e' (show A × B from p).2)) = (show A × B from p)
    rw [e.symm_apply_apply, e'.symm_apply_apply]
    rfl
  right_inv t := by
    induction t using Quot.ind with | mk p => ?_
    change TopSmash.mk (kMap _ _ (kMap _ _ p)) = TopSmash.mk p
    congr 1
    change (e (e.symm (show A' × B' from p).1), e' (e'.symm (show A' × B' from p).2)) =
      (show A' × B' from p)
    rw [e.apply_symm_apply, e'.apply_symm_apply]
    rfl
  continuous_toFun := TopSmash.continuous_map _ _ _ _
  continuous_invFun := TopSmash.continuous_map _ _ _ _

variable (a₀ : A) (b₀ : B) (c₀ : C)

/-- The base of `A ∧ B`. -/
abbrev smashBase : TopSmash a₀ b₀ := TopSmash.mk (kPair a₀ b₀)

/-- The inner formula `(a, b) ↦ [a, [b, c]]`. -/
def assocInner (c : C) :
    TopSmash a₀ b₀ → TopSmash a₀ (smashBase b₀ c₀) :=
  Quot.lift (fun q : KSpace (A × B) =>
      (TopSmash.mk (kPair (show A × B from q).1 (TopSmash.mk (kPair (show A × B from q).2 c) :
        TopSmash b₀ c₀)) : TopSmash a₀ (smashBase b₀ c₀)))
    fun q q' ⟨hq, hq'⟩ => by
      have key : ∀ q : KSpace (A × B), ((show A × B from q).1 = a₀ ∨ (show A × B from q).2 = b₀) →
          (TopSmash.mk (kPair (show A × B from q).1 (TopSmash.mk (kPair (show A × B from q).2 c) :
            TopSmash b₀ c₀)) : TopSmash a₀ (smashBase b₀ c₀)) = TopSmash.mk (kPair a₀ (smashBase b₀ c₀)) := by
        intro q hq
        rcases hq with h | h
        · exact TopSmash.mk_eq_of_wedge (Or.inl h) (Or.inl rfl)
        · have : (TopSmash.mk (kPair (show A × B from q).2 c) : TopSmash b₀ c₀) = smashBase b₀ c₀ :=
            TopSmash.mk_eq_of_wedge (Or.inl h) (Or.inl rfl)
          exact TopSmash.mk_eq_of_wedge (Or.inr this) (Or.inl rfl)
      exact (key q hq).trans (key q' hq').symm

/-- **The topological associator** `(A ∧ B) ∧ C → A ∧ (B ∧ C)`, `[[a, b], c] ↦ [a, [b, c]]`. -/
def topAssoc : TopSmash (smashBase a₀ b₀) c₀ → TopSmash a₀ (smashBase b₀ c₀) :=
  Quot.lift (fun p : KSpace (TopSmash a₀ b₀ × C) =>
      assocInner a₀ b₀ c₀ (show TopSmash a₀ b₀ × C from p).2 (show TopSmash a₀ b₀ × C from p).1)
    fun p p' ⟨hp, hp'⟩ => by
      have key : ∀ p : KSpace (TopSmash a₀ b₀ × C),
          ((show TopSmash a₀ b₀ × C from p).1 = smashBase a₀ b₀ ∨ (show TopSmash a₀ b₀ × C from p).2 = c₀) →
          assocInner a₀ b₀ c₀ (show TopSmash a₀ b₀ × C from p).2 (show TopSmash a₀ b₀ × C from p).1 =
            TopSmash.mk (kPair a₀ (smashBase b₀ c₀)) := by
        rintro ⟨s, c⟩ hp
        change assocInner a₀ b₀ c₀ c s = _
        rcases hp with h | h
        · change s = smashBase a₀ b₀ at h
          subst h
          exact TopSmash.mk_eq_of_wedge (Or.inl rfl) (Or.inl rfl)
        · change c = c₀ at h
          rw [h]
          induction s using Quot.ind with | mk q => ?_
          have : (TopSmash.mk (kPair (show A × B from q).2 c₀) : TopSmash b₀ c₀) = smashBase b₀ c₀ :=
            TopSmash.mk_eq_of_wedge (Or.inr rfl) (Or.inl rfl)
          exact TopSmash.mk_eq_of_wedge (Or.inr this) (Or.inl rfl)
      exact (key p hp).trans (key p' hp').symm

lemma topAssoc_mk (a : A) (b : B) (c : C) :
    topAssoc a₀ b₀ c₀ (TopSmash.mk (kPair (TopSmash.mk (kPair a b) : TopSmash a₀ b₀) c)) =
      TopSmash.mk (kPair a (TopSmash.mk (kPair b c) : TopSmash b₀ c₀)) := rfl

end TopMaps

namespace PtSSet

variable (X Y Z : PtSSet.{u})

/-- The simplicial associator `(X ∧ Y) ∧ Z ⟶ X ∧ (Y ∧ Z)`. -/
def smashAssoc : smash (smash X Y) Z ⟶ smash X (smash Y Z) where
  app K := PointedSmash.assocHom (X.obj K) (Y.obj K) (Z.obj K)
  naturality _ _ _ := PointedSmash.hom_ext_left fun _ _ _ => rfl

lemma realizationSmashHomeo_realBase :
    realizationSmashHomeo X Y (realBase (smash X Y)) = smashBase (realBase X) (realBase Y) := by
  have hb : realBase (smash X Y) = SSet.toTop.map (smashQuot X Y)
      (SSet.toTop.map (CartesianMonoidalCategory.lift (basepoint X) (basepoint Y))
        (stdSimplexHomeo 0 default)) := by
    change _ = (SSet.toTop.map _ ≫ SSet.toTop.map _) _
    rw [← Functor.map_comp]
    have : CartesianMonoidalCategory.lift (basepoint X) (basepoint Y) ≫ smashQuot X Y =
        basepoint (smash X Y) := by
      ext K x
      exact PointedSmash.mk_point_left _
    rw [this]
    rfl
  rw [hb, realizationSmashHomeo_smashQuot]
  congr 1
  change (cgwhProductHomeo _ _ _ : _ × _) = (realBase X, realBase Y)
  rw [cgwhProductHomeo_apply]
  refine Prod.ext ?_ ?_
  · change (SSet.toTop.map _ ≫ SSet.toTop.map _) _ = _
    rw [← Functor.map_comp]
    rfl
  · change (SSet.toTop.map _ ≫ SSet.toTop.map _) _ = _
    rw [← Functor.map_comp]
    rfl

/-- `|(X ∧ Y) ∧ Z| → (|X| ∧ |Y|) ∧ |Z|`. -/
noncomputable def realL (z : |toSSet.obj (smash (smash X Y) Z)|) :
    TopSmash (smashBase (realBase X) (realBase Y)) (realBase Z) :=
  TopSmash.map (realizationSmashHomeo X Y : C(_, _)) (ContinuousMap.id _)
    (realizationSmashHomeo_realBase X Y) rfl (realizationSmashHomeo (smash X Y) Z z)

/-- `|X ∧ (Y ∧ Z)| → |X| ∧ (|Y| ∧ |Z|)`. -/
noncomputable def realR (z : |toSSet.obj (smash X (smash Y Z))|) :
    TopSmash (realBase X) (smashBase (realBase Y) (realBase Z)) :=
  TopSmash.map (ContinuousMap.id _) (realizationSmashHomeo Y Z : C(_, _)) rfl
    (realizationSmashHomeo_realBase Y Z) (realizationSmashHomeo X (smash Y Z) z)

/-- The triple quotient `(X × Y) × Z → (X ∧ Y) ∧ Z`. -/
def q3 : (toSSet.obj X ⊗ toSSet.obj Y) ⊗ toSSet.obj Z ⟶ toSSet.obj (smash (smash X Y) Z) :=
  (smashQuot X Y ▷ toSSet.obj Z) ≫ smashQuot (smash X Y) Z

/-- The triple quotient `X × (Y × Z) → X ∧ (Y ∧ Z)`. -/
def q3' : toSSet.obj X ⊗ (toSSet.obj Y ⊗ toSSet.obj Z) ⟶ toSSet.obj (smash X (smash Y Z)) :=
  (toSSet.obj X ◁ smashQuot Y Z) ≫ smashQuot X (smash Y Z)

lemma q3_assoc : q3 X Y Z ≫ toSSet.map (smashAssoc X Y Z) = (α_ _ _ _).hom ≫ q3' X Y Z := by
  ext K x
  rfl

lemma surjective_q3 : Function.Surjective (SSet.toTop.map (q3 X Y Z)) := by
  have h1 : Epi (smashQuot X Y ▷ toSSet.obj Z) := by
    rw [NatTrans.epi_iff_epi_app]
    intro K
    rw [epi_iff_surjective]
    rintro ⟨s, c⟩
    obtain ⟨a, b, rfl⟩ := PointedSmash.mk_surjective s
    exact ⟨((a, b), c), rfl⟩
  have h2 : Epi (SSet.toTop.map (smashQuot X Y ▷ toSSet.obj Z)) := inferInstance
  rw [TopCat.epi_iff_surjective] at h2
  have e : SSet.toTop.map (q3 X Y Z) = SSet.toTop.map (smashQuot X Y ▷ toSSet.obj Z) ≫
      SSet.toTop.map (smashQuot (smash X Y) Z) := Functor.map_comp _ _ _
  intro y
  obtain ⟨a, ha⟩ := toTop_smashQuot_surjective _ _ y
  obtain ⟨b, rfl⟩ := h2 a
  refine ⟨b, ?_⟩
  rw [e, ConcreteCategory.comp_apply]
  exact ha

lemma toTop_comp_apply {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : |A|) :
    SSet.toTop.map (f ≫ g) x = SSet.toTop.map g (SSet.toTop.map f x) := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

lemma cgwh_eq {K M : SSet.{u}} (z : |K ⊗ M|) :
    cgwhProductHomeo K M z = kPair (SSet.toTop.map (CartesianMonoidalCategory.fst K M) z)
      (SSet.toTop.map (CartesianMonoidalCategory.snd K M) z) :=
  cgwhProductHomeo_apply K M z

lemma kMap_left (w : |(toSSet.obj X ⊗ toSSet.obj Y) ⊗ toSSet.obj Z|) :
    kMap (realizationSmashHomeo X Y : C(_, _)) (ContinuousMap.id _)
      (cgwhProductHomeo _ _ (SSet.toTop.map (smashQuot X Y ▷ toSSet.obj Z) w)) =
      kPair (TopSmash.mk (cgwhProductHomeo _ _ (SSet.toTop.map (CartesianMonoidalCategory.fst _ _) w)) :
        TopSmash (realBase X) (realBase Y))
        (SSet.toTop.map (CartesianMonoidalCategory.snd _ _) w) := by
  rw [cgwh_eq]
  change (realizationSmashHomeo X Y (SSet.toTop.map (CartesianMonoidalCategory.fst _ _)
      (SSet.toTop.map (smashQuot X Y ▷ toSSet.obj Z) w)),
    SSet.toTop.map (CartesianMonoidalCategory.snd _ _)
      (SSet.toTop.map (smashQuot X Y ▷ toSSet.obj Z) w)) = _
  rw [← toTop_comp_apply, ← toTop_comp_apply, CartesianMonoidalCategory.whiskerRight_fst,
    CartesianMonoidalCategory.whiskerRight_snd, toTop_comp_apply, realizationSmashHomeo_smashQuot]

lemma kMap_right (v : |toSSet.obj X ⊗ (toSSet.obj Y ⊗ toSSet.obj Z)|) :
    kMap (ContinuousMap.id _) (realizationSmashHomeo Y Z : C(_, _))
      (cgwhProductHomeo _ _ (SSet.toTop.map (toSSet.obj X ◁ smashQuot Y Z) v)) =
      kPair (SSet.toTop.map (CartesianMonoidalCategory.fst _ _) v)
        (TopSmash.mk (cgwhProductHomeo _ _ (SSet.toTop.map (CartesianMonoidalCategory.snd _ _) v)) :
          TopSmash (realBase Y) (realBase Z)) := by
  rw [cgwh_eq]
  change (SSet.toTop.map (CartesianMonoidalCategory.fst _ _)
      (SSet.toTop.map (toSSet.obj X ◁ smashQuot Y Z) v),
    realizationSmashHomeo Y Z (SSet.toTop.map (CartesianMonoidalCategory.snd _ _)
      (SSet.toTop.map (toSSet.obj X ◁ smashQuot Y Z) v))) = _
  rw [← toTop_comp_apply, ← toTop_comp_apply, CartesianMonoidalCategory.whiskerLeft_fst,
    CartesianMonoidalCategory.whiskerLeft_snd, toTop_comp_apply, realizationSmashHomeo_smashQuot]

/-- **Realization respects associativity.** -/
theorem realizationSmash_assoc (z : |toSSet.obj (smash (smash X Y) Z)|) :
    realR X Y Z (SSet.toTop.map (toSSet.map (smashAssoc X Y Z)) z) =
      topAssoc (realBase X) (realBase Y) (realBase Z) (realL X Y Z z) := by
  obtain ⟨w, rfl⟩ := surjective_q3 X Y Z z
  have hR : SSet.toTop.map (toSSet.map (smashAssoc X Y Z)) (SSet.toTop.map (q3 X Y Z) w) =
      SSet.toTop.map (q3' X Y Z) (SSet.toTop.map (α_ _ _ _).hom w) := by
    rw [← toTop_comp_apply, ← toTop_comp_apply, q3_assoc]
  rw [hR]
  have e3 : SSet.toTop.map (q3 X Y Z) w = SSet.toTop.map (smashQuot (smash X Y) Z)
      (SSet.toTop.map (smashQuot X Y ▷ toSSet.obj Z) w) := toTop_comp_apply _ _ _
  have e3' : ∀ v, SSet.toTop.map (q3' X Y Z) v = SSet.toTop.map (smashQuot X (smash Y Z))
      (SSet.toTop.map (toSSet.obj X ◁ smashQuot Y Z) v) := fun v => toTop_comp_apply _ _ _
  unfold realL realR
  rw [e3, e3', realizationSmashHomeo_smashQuot, realizationSmashHomeo_smashQuot]
  change TopSmash.mk (kMap _ _ _) = topAssoc _ _ _ (TopSmash.mk (kMap _ _ _))
  rw [kMap_left, kMap_right, cgwh_eq, cgwh_eq, topAssoc_mk, ← toTop_comp_apply, ← toTop_comp_apply,
    ← toTop_comp_apply, ← toTop_comp_apply, ← toTop_comp_apply,
    CartesianMonoidalCategory.associator_hom_fst, CartesianMonoidalCategory.associator_hom_snd_fst,
    CartesianMonoidalCategory.associator_hom_snd_snd, toTop_comp_apply, toTop_comp_apply]

/-- The simplicial associator as an isomorphism. -/
def smashAssocIso : smash (smash X Y) Z ≅ smash X (smash Y Z) where
  hom := smashAssoc X Y Z
  inv := { app := fun K => PointedSmash.assocInv (X.obj K) (Y.obj K) (Z.obj K)
           naturality := fun _ _ _ => PointedSmash.hom_ext_right fun _ _ _ => rfl }
  hom_inv_id := NatTrans.ext <| funext fun K => (PointedSmash.assoc (X.obj K) (Y.obj K) (Z.obj K)).hom_inv_id
  inv_hom_id := NatTrans.ext <| funext fun K => (PointedSmash.assoc (X.obj K) (Y.obj K) (Z.obj K)).inv_hom_id

end PtSSet

end StableAdams.GammaSpaceHomotopyTheory
