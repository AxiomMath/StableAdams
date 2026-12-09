module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.Naturality
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.Pushout
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak invariance of the rigid quotient, in every universe

Universe-polymorphic tools (at `SSet.{u}`, `GradedGamma.{u}`) for the transfer of the
sectioned-fibration clauses (2) and (3), using the universe-polymorphic gluing lemma
`StableAdams.SectionedFibrationClassification.Univ.MonoGlueU.pushout_weq`.
The rigid quotient `rQuot`, `pd`, `rQuotMapH` are universe-polymorphic.

* `sprodU`, `sprodMapU`, `sprodLiftU`: finite products of simplicial sets; `weq_sprodMap`: finite
  products of weak equivalences are weak;
* `weq_of_isPushout`, `WeakOn.sup`, `weakOn_finset_sup`: gluing of weak equivalences along pushout
  squares and finite unions of subcomplexes;
* `weakOn_rUnion`, **`weq_rQuotMapH_of_weak`**: a morphism of Γ-spaces with rigid sections that is
  weak on every rigid section of the block is weak on the collapse unions and on the rigid
  quotients;
* `singProd`, `singProd_natural`: the product `∏_s d_s^E` of the singleton structural lifts, natural
  in morphisms of Γ-spaces with rigid sections.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

/-! ### Finite products -/

/-- The iterated product `A 0 × (A 1 × ⋯)`, with empty product `𝟙_`. -/
def sprodU : ∀ {k : ℕ}, (Fin k → SSet.{u}) → SSet.{u}
  | 0, _ => 𝟙_ SSet.{u}
  | _ + 1, A => A 0 ⊗ sprodU fun t => A t.succ

/-- The product of maps. -/
def sprodMapU : ∀ {k : ℕ} {A B : Fin k → SSet.{u}}, (∀ t, A t ⟶ B t) → (sprodU A ⟶ sprodU B)
  | 0, _, _, _ => 𝟙 _
  | _ + 1, _, _, f => f 0 ⊗ₘ sprodMapU fun t => f t.succ

/-- The lift into a product. -/
def sprodLiftU : ∀ {k : ℕ} {X : SSet.{u}} {A : Fin k → SSet.{u}}, (∀ t, X ⟶ A t) → (X ⟶ sprodU A)
  | 0, _, _, _ => toUnit _
  | _ + 1, _, _, f => lift (f 0) (sprodLiftU fun t => f t.succ)

theorem sprodLift_compU : ∀ {k : ℕ} {X : SSet.{u}} {A B : Fin k → SSet.{u}} (f : ∀ t, X ⟶ A t)
    (g : ∀ t, A t ⟶ B t), sprodLiftU f ≫ sprodMapU g = sprodLiftU fun t => f t ≫ g t
  | 0, _, _, _, _, _ => toUnit_unique _ _
  | _ + 1, _, _, _, f, g => by
    change lift (f 0) (sprodLiftU fun t => f t.succ) ≫ (g 0 ⊗ₘ sprodMapU fun t => g t.succ) =
      lift (f 0 ≫ g 0) (sprodLiftU fun t => f t.succ ≫ g t.succ)
    rw [lift_map, sprodLift_compU]

theorem comp_sprodLiftU : ∀ {k : ℕ} {Y X : SSet.{u}} {A : Fin k → SSet.{u}} (h : Y ⟶ X)
    (f : ∀ t, X ⟶ A t), h ≫ sprodLiftU f = sprodLiftU fun t => h ≫ f t
  | 0, _, _, _, _, _ => toUnit_unique _ _
  | _ + 1, _, _, _, h, f => by
    change h ≫ lift (f 0) (sprodLiftU fun t => f t.succ) =
      lift (h ≫ f 0) (sprodLiftU fun t => h ≫ f t.succ)
    rw [comp_lift, comp_sprodLiftU]

/-- **Finite products of weak equivalences are weak.** -/
theorem weq_sprodMap : ∀ {k : ℕ} {A B : Fin k → SSet.{u}} (f : ∀ t, A t ⟶ B t),
    (∀ t, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (f t)) → StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (sprodMapU f)
  | 0, _, _, _, _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _
  | _ + 1, _, _, f, hf =>
    StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_tensorHom (hf 0) (weq_sprodMap (fun t => f t.succ) fun t => hf t.succ)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

end

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

open scoped Classical

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

/-- **The gluing lemma for arbitrary pushout squares.** -/
theorem weq_of_isPushout {W X Y Z S T P P' : SSet.{u}} {f₁ : S ⟶ W} {f₂ : S ⟶ X} {g₁ : T ⟶ Y} {g₂ : T ⟶ Z}
    [Mono f₁] [Mono g₁] {a : W ⟶ P} {b : X ⟶ P} {c : Y ⟶ P'} {d : Z ⟶ P'} (H : IsPushout f₁ f₂ a b)
    (H' : IsPushout g₁ g₂ c d) (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (eq₁ : f₁ ≫ i₁ = i₃ ≫ g₁)
    (eq₂ : f₂ ≫ i₂ = i₃ ≫ g₂) (h₁ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i₁)
    (h₂ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i₂) (h₃ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i₃) (m : P ⟶ P')
    (ha : a ≫ m = i₁ ≫ c) (hb : b ≫ m = i₂ ≫ d) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence m := by
  have e : m = H.isoPushout.hom ≫ pushout.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂ ≫ H'.isoPushout.inv := by
    refine H.hom_ext ?_ ?_
    · rw [ha, IsPushout.inl_isoPushout_hom_assoc, pushout.inl_desc_assoc, Category.assoc,
        IsPushout.inl_isoPushout_inv]
    · rw [hb, IsPushout.inr_isoPushout_hom_assoc, pushout.inr_desc_assoc, Category.assoc,
        IsPushout.inr_isoPushout_inv]
  rw [e]
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    ((StableAdams.SectionedFibrationClassification.Univ.MonoGlueU.pushout_weq f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂ h₁ h₂ h₃).comp
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- `f(A) ⊆ B`. -/
def MapsTo (A : X.Subcomplex) (B : Y.Subcomplex) : Prop := SSet.Subcomplex.range (A.ι ≫ f) ≤ B

/-- The restriction `A ⟶ B`. -/
def rest {A : X.Subcomplex} {B : Y.Subcomplex} (h : MapsTo f A B) : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
  SSet.Subcomplex.lift (A.ι ≫ f) h

theorem rest_ι {A : X.Subcomplex} {B : Y.Subcomplex} (h : MapsTo f A B) : rest f h ≫ B.ι = A.ι ≫ f := rfl

/-- The restriction of `f` to `A → B` is a weak equivalence. -/
def WeakOn (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∃ h : MapsTo f A B, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rest f h)

variable {f}

theorem WeakOn.congr {A A' : X.Subcomplex} {B B' : Y.Subcomplex} (hA : A = A') (hB : B = B')
    (h : WeakOn f A B) : WeakOn f A' B' := by
  subst hA; subst hB; exact h

theorem mapsTo_sup {A₁ A₂ : X.Subcomplex} {B₁ B₂ : Y.Subcomplex} (h₁ : MapsTo f A₁ B₁) (h₂ : MapsTo f A₂ B₂) :
    MapsTo f (A₁ ⊔ A₂) (B₁ ⊔ B₂) := by
  intro k y hy
  obtain ⟨⟨x, hx⟩, rfl⟩ := hy
  rcases hx with hx | hx
  · exact Or.inl (h₁ k ⟨⟨x, hx⟩, rfl⟩)
  · exact Or.inr (h₂ k ⟨⟨x, hx⟩, rfl⟩)

variable (f) in
/-- The empty union. -/
theorem weakOn_bot : WeakOn f ⊥ ⊥ := by
  have h : MapsTo f ⊥ ⊥ := by
    intro k y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := hy
    exact hx.elim
  refine ⟨h, ?_⟩
  have : IsIso (rest f h) := ⟨⟨SSet.Subcomplex.isInitialBot.to _, SSet.Subcomplex.isInitialBot.hom_ext _ _,
    SSet.Subcomplex.isInitialBot.hom_ext _ _⟩⟩
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- **Gluing on a union of two subcomplexes.** -/
theorem WeakOn.sup {A₁ A₂ : X.Subcomplex} {B₁ B₂ : Y.Subcomplex} (h₁ : WeakOn f A₁ B₁) (h₂ : WeakOn f A₂ B₂)
    (h₃ : WeakOn f (A₁ ⊓ A₂) (B₁ ⊓ B₂)) : WeakOn f (A₁ ⊔ A₂) (B₁ ⊔ B₂) := by
  obtain ⟨m₁, w₁⟩ := h₁
  obtain ⟨m₂, w₂⟩ := h₂
  obtain ⟨m₃, w₃⟩ := h₃
  refine ⟨mapsTo_sup m₁ m₂, ?_⟩
  exact weq_of_isPushout
    (SSet.Subcomplex.BicartSq.isPushout (⟨rfl, rfl⟩ : SSet.Subcomplex.BicartSq (A₁ ⊓ A₂) A₁ A₂ (A₁ ⊔ A₂)))
    (SSet.Subcomplex.BicartSq.isPushout (⟨rfl, rfl⟩ : SSet.Subcomplex.BicartSq (B₁ ⊓ B₂) B₁ B₂ (B₁ ⊔ B₂)))
    (rest f m₁) (rest f m₂) (rest f m₃) ((cancel_mono B₁.ι).1 rfl) ((cancel_mono B₂.ι).1 rfl) w₁ w₂ w₃
    (rest f (mapsTo_sup m₁ m₂)) ((cancel_mono (B₁ ⊔ B₂).ι).1 rfl) ((cancel_mono (B₁ ⊔ B₂).ι).1 rfl)

theorem subcomplex_sup_inf {Z : SSet.{u}} (A₁ A₂ C : Z.Subcomplex) : (A₁ ⊔ A₂) ⊓ C = A₁ ⊓ C ⊔ A₂ ⊓ C := by
  ext k x
  change (x ∈ A₁.obj k ∨ x ∈ A₂.obj k) ∧ x ∈ C.obj k ↔ (x ∈ A₁.obj k ∧ x ∈ C.obj k) ∨ (x ∈ A₂.obj k ∧ x ∈ C.obj k)
  tauto

theorem finset_sup_inf {α : Type*} [DecidableEq α] {Z : SSet.{u}} (A : α → Z.Subcomplex) (C : Z.Subcomplex)
    (s : Finset α) : s.sup A ⊓ C = s.sup (fun a => A a ⊓ C) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sup_insert, Finset.sup_insert, subcomplex_sup_inf, ih]

/-- **Finite gluing**: weak on every nonempty finite intersection implies weak on the finite union. -/
theorem weakOn_finset_sup {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ (A : α → X.Subcomplex) (B : α → Y.Subcomplex),
      (∀ t ⊆ s, t.Nonempty → WeakOn f (t.inf A) (t.inf B)) → WeakOn f (s.sup A) (s.sup B) := by
  induction s using Finset.induction_on with
  | empty => intro A B _; simpa using weakOn_bot f
  | insert b s hb ih =>
    intro A B hyp
    rw [Finset.sup_insert, Finset.sup_insert]
    have hb' : WeakOn f (A b) (B b) :=
      (hyp {b} (by simp) (by simp)).congr (Finset.inf_singleton) (Finset.inf_singleton)
    have hs : WeakOn f (s.sup A) (s.sup B) :=
      ih A B fun t ht hn => hyp t (ht.trans (Finset.subset_insert _ _)) hn
    refine hb'.sup hs ?_
    have hI : WeakOn f (s.sup fun a => A a ⊓ A b) (s.sup fun a => B a ⊓ B b) := by
      refine ih (fun a => A a ⊓ A b) (fun a => B a ⊓ B b) fun t ht hn => ?_
      refine (hyp (insert b t) (Finset.insert_subset_insert b ht) (Finset.insert_nonempty b t)).congr ?_ ?_
      · rw [Finset.inf_insert, show (fun a => A a ⊓ A b) = A ⊓ fun _ => A b from rfl, Finset.inf_inf,
          Finset.inf_const hn, inf_comm]
      · rw [Finset.inf_insert, show (fun a => B a ⊓ B b) = B ⊓ fun _ => B b from rfl, Finset.inf_inf,
          Finset.inf_const hn, inf_comm]
    refine hI.congr ?_ ?_
    · rw [← finset_sup_inf, inf_comm]
    · rw [← finset_sup_inf, inf_comm]

section RigS

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable {G G' : GradedGamma.{u}} {Xr : RigS G} {Yr : RigS G'} (h : RigSHom Xr Yr) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- **Weak invariance of the rigid quotient** under a morphism of Γ-spaces with rigid sections. -/
theorem weq_rQuotMapH (hE : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (h.φ m I U))
    (hB : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (h.φ m I (zeroRS m)))
    (hL : WeakOn (h.φ m I U) (rUnion Xr d I U) (rUnion Yr d I U)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rQuotMapH h d I U) := by
  obtain ⟨_, w⟩ := hL
  unfold rQuotMapH
  exact StableAdams.SectionedFibrationClassification.Univ.MonoGlueU.pushout_weq _ _ _ _ _ _ _ _ _ hE hB w

end RigS

section Functor

variable {m : ℕ} (F : RS m ⥤ SSet.{u}) (U : RS m)

instance mono_map_incl {S T : RS m} (h : S.carrier ⊆ T.carrier) : Mono (F.map (incl h)) := by
  have e : F.map (incl h) ≫ F.map (retr h) = 𝟙 _ := by
    rw [← F.map_comp, RigS.incl_retr_self, F.map_id]
  exact mono_of_mono_fac e

/-- The pointed intersection `S ∩ T`. -/
abbrev rsInter (S T : RS m) : RS m := ⟨S.carrier ∩ T.carrier, Finset.mem_inter.2 ⟨S.base_mem, T.base_mem⟩⟩

/-- **`F(S) ∩ F(T) = F(S ∩ T)`** inside `F U`. -/
theorem range_incl_inf {S T : RS m} (hS : S.carrier ⊆ U.carrier) (hT : T.carrier ⊆ U.carrier) :
    SSet.Subcomplex.range (F.map (incl hS)) ⊓ SSet.Subcomplex.range (F.map (incl hT)) =
      SSet.Subcomplex.range (F.map (incl (S := rsInter S T) (T := U) (Finset.inter_subset_left.trans hS))) := by
  have eρ : (incl hS : S ⟶ U) ≫ retr hT =
      (retr Finset.inter_subset_left : S ⟶ rsInter S T) ≫ incl Finset.inter_subset_right :=
    RigidSubset.hom_ext (by
      change S.carrier ∩ T.carrier = (S.carrier ∩ T.carrier) ∩ (S.carrier ∩ T.carrier)
      rw [Finset.inter_self])
  have eT : (incl Finset.inter_subset_right : rsInter S T ⟶ T) ≫ incl hT =
      incl (Finset.inter_subset_left.trans hS) :=
    RigidSubset.hom_ext (by
      change (S.carrier ∩ T.carrier) ∩ T.carrier = S.carrier ∩ T.carrier
      exact Finset.inter_eq_left.2 Finset.inter_subset_right)
  have eS : (incl Finset.inter_subset_left : rsInter S T ⟶ S) ≫ incl hS =
      incl (Finset.inter_subset_left.trans hS) :=
    RigidSubset.hom_ext (by
      change (S.carrier ∩ T.carrier) ∩ S.carrier = S.carrier ∩ T.carrier
      exact Finset.inter_eq_left.2 Finset.inter_subset_left)
  refine le_antisymm ?_ ?_
  · intro k x hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    refine ⟨(F.map (retr Finset.inter_subset_left : S ⟶ rsInter S T)).app k a, ?_⟩
    have E1 : F.map (retr Finset.inter_subset_left : S ⟶ rsInter S T) ≫
        F.map (incl (Finset.inter_subset_left.trans hS)) =
          F.map (incl hS) ≫ F.map (retr hT) ≫ F.map (incl hT) := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← Category.assoc, eρ, Category.assoc, eT]
    change (F.map (retr Finset.inter_subset_left : S ⟶ rsInter S T) ≫
      F.map (incl (Finset.inter_subset_left.trans hS))).app k a = x
    rw [E1]
    change (F.map (incl hT)).app k ((F.map (retr hT)).app k ((F.map (incl hS)).app k a)) = x
    rw [ha, ← hb]
    change ((F.map (incl hT) ≫ F.map (retr hT)) ≫ F.map (incl hT)).app k b = (F.map (incl hT)).app k b
    rw [← F.map_comp, RigS.incl_retr_self, F.map_id, Category.id_comp]
  · intro k x hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨⟨(F.map (incl Finset.inter_subset_left : rsInter S T ⟶ S)).app k c, ?_⟩,
      ⟨(F.map (incl Finset.inter_subset_right : rsInter S T ⟶ T)).app k c, ?_⟩⟩
    · rw [← hc]
      exact congrArg (fun φ => φ.app k c) (by rw [← F.map_comp, eS] :
        F.map (incl Finset.inter_subset_left : rsInter S T ⟶ S) ≫ F.map (incl hS) =
          F.map (incl (Finset.inter_subset_left.trans hS)))
    · rw [← hc]
      exact congrArg (fun φ => φ.app k c) (by rw [← F.map_comp, eT] :
        F.map (incl Finset.inter_subset_right : rsInter S T ⟶ T) ≫ F.map (incl hT) =
          F.map (incl (Finset.inter_subset_left.trans hS)))

/-- The piece `F(c) ⊆ F(U)` for a pointed `c ⊆ U` (and `⊥` otherwise). -/
def piece (c : Finset (Fin (m + 1))) : (F.obj U).Subcomplex :=
  if h : (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier then
    SSet.Subcomplex.range (F.map (incl (S := (⟨c, h.1⟩ : RS m)) (T := U) h.2))
  else ⊥

theorem piece_of (c : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ c) (hc : c ⊆ U.carrier) :
    piece F U c = SSet.Subcomplex.range (F.map (incl (S := (⟨c, h0⟩ : RS m)) (T := U) hc)) :=
  dite_eq_left_of_eq_true (eq_true ⟨h0, hc⟩)

theorem inf_mem_zero {t : Finset (Finset (Fin (m + 1)))} (hall : ∀ c ∈ t, (0 : Fin (m + 1)) ∈ c) :
    (0 : Fin (m + 1)) ∈ t.inf id :=
  Finset.singleton_subset_iff.1 (Finset.le_inf fun c hc => Finset.singleton_subset_iff.2 (hall c hc))

theorem inf_sub {t : Finset (Finset (Fin (m + 1)))} (hn : t.Nonempty) (hall : ∀ c ∈ t, c ⊆ U.carrier) :
    t.inf id ⊆ U.carrier := by
  obtain ⟨c, hc⟩ := hn
  exact (Finset.inf_le (f := id) hc).trans (hall c hc)

/-- **Finite intersections of pieces are pieces.** -/
theorem inf_piece {t : Finset (Finset (Fin (m + 1)))} (hn : t.Nonempty) :
    (∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier) → t.inf (piece F U) = piece F U (t.inf id) := by
  refine Finset.Nonempty.cons_induction (motive := fun t _ =>
    (∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier) → t.inf (piece F U) = piece F U (t.inf id)) ?_ ?_ hn
  · intro a _
    simp
  · intro a s ha hs ih hall
    have hs' : ∀ c ∈ s, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier :=
      fun c hc => hall c (Finset.mem_cons.2 (Or.inr hc))
    have haa := hall a (Finset.mem_cons_self a s)
    rw [Finset.cons_eq_insert, Finset.inf_insert, Finset.inf_insert, ih hs']
    have h0 := inf_mem_zero (t := s) fun c hc => (hs' c hc).1
    have hU := inf_sub U hs fun c hc => (hs' c hc).2
    rw [piece_of F U a haa.1 haa.2, piece_of F U _ h0 hU, range_incl_inf]
    exact (piece_of F U _ (Finset.mem_inter.2 ⟨haa.1, h0⟩) (Finset.inter_subset_left.trans haa.2)).symm

end Functor

/-- **A map restricting along monos to a weak map is weak on the ranges.** -/
theorem weakOn_range {P P' X Y : SSet.{u}} (f : X ⟶ Y) (i : P ⟶ X) [Mono i] (i' : P' ⟶ Y) [Mono i']
    (φ : P ⟶ P') (hφ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence φ) (hc : i ≫ f = φ ≫ i') :
    WeakOn f (SSet.Subcomplex.range i) (SSet.Subcomplex.range i') := by
  have hm : MapsTo f (SSet.Subcomplex.range i) (SSet.Subcomplex.range i') := by
    intro k y hy
    obtain ⟨⟨x, ⟨a, rfl⟩⟩, rfl⟩ := hy
    exact ⟨φ.app k a, (congrArg (fun g => g.app k a) hc).symm⟩
  refine ⟨hm, ?_⟩
  have e : SSet.Subcomplex.toRange i ≫ rest f hm = φ ≫ SSet.Subcomplex.toRange i' :=
    (cancel_mono (SSet.Subcomplex.range i').ι).1 (by
      rw [Category.assoc, rest_ι, ← Category.assoc, SSet.Subcomplex.toRange_ι, Category.assoc,
        SSet.Subcomplex.toRange_ι, hc])
  have e' : rest f hm = inv (SSet.Subcomplex.toRange i) ≫ φ ≫ SSet.Subcomplex.toRange i' :=
    (IsIso.eq_inv_comp _).2 e
  rw [e']
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    (hφ.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

section RigS

variable {G G' : GradedGamma.{u}} {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- The indices of the pieces of the collapse union: the zero section and the corrected collapse collection. -/
def collapseIdx : Finset (Finset (Fin (m + 1))) :=
  U.carrier.powerset.filter fun c =>
    ∃ h0 : (0 : Fin (m + 1)) ∈ c, (⟨c, h0⟩ : RS m) = zeroRS m ∨ (⟨c, h0⟩ : RS m) ∈ rCollapse d I U

theorem mem_collapseIdx {c : Finset (Fin (m + 1))} (hc : c ∈ collapseIdx d I U) :
    (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier := by
  obtain ⟨h1, h0, -⟩ := Finset.mem_filter.1 hc
  exact ⟨h0, Finset.mem_powerset.1 h1⟩

/-- **The collapse union is the finite union of its pieces.** -/
theorem rUnion_eq_sup (X : RigS G) : rUnion X d I U = (collapseIdx d I U).sup (piece (X.sec m I) U) := by
  refine le_antisymm (sup_le ?_ (iSup_le fun T => ?_)) (Finset.sup_le fun c hc => ?_)
  · have hmem : (zeroRS m).carrier ∈ collapseIdx d I U :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (zeroRS_le m U), (zeroRS m).base_mem, Or.inl rfl⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
    rw [piece_of _ U _ (zeroRS m).base_mem (zeroRS_le m U)]
  · have hmem : T.1.carrier ∈ collapseIdx d I U :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 T.2.1.1, T.1.base_mem, Or.inr T.2⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
    rw [piece_of _ U _ T.1.base_mem T.2.1.1]
  · obtain ⟨h1, h0, hP⟩ := Finset.mem_filter.1 hc
    have hcU := Finset.mem_powerset.1 h1
    rw [piece_of _ U c h0 hcU]
    rcases hP with hz | hT
    · have hc0 : c = (zeroRS m).carrier := congrArg RigidSubset.carrier hz
      subst hc0
      exact le_rUnion_zsec X d I U
    · exact le_sup_of_le_right (le_iSup (fun T : {T : RS m // T ∈ rCollapse d I U} =>
        SSet.Subcomplex.range ((X.sec m I).map (incl T.2.1.1))) ⟨⟨c, h0⟩, hT⟩)

variable {X : RigS G} {Y : RigS G'} (h : RigSHom X Y)

/-- **A morphism weak on every rigid section `E^V`, `V ⊆ U`, is weak on the collapse unions.** -/
theorem weakOn_rUnion
    (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (h.φ m I V)) :
    WeakOn (h.φ m I U) (rUnion X d I U) (rUnion Y d I U) := by
  refine (weakOn_finset_sup (collapseIdx d I U) (piece (X.sec m I) U) (piece (Y.sec m I) U) ?_).congr
    (rUnion_eq_sup d I U X).symm (rUnion_eq_sup d I U Y).symm
  intro t ht hn
  have hall : ∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier := fun c hc => mem_collapseIdx d I U (ht hc)
  rw [inf_piece _ U hn hall, inf_piece _ U hn hall]
  have h0 := inf_mem_zero (t := t) fun c hc => (hall c hc).1
  have hU := inf_sub U hn fun c hc => (hall c hc).2
  rw [piece_of _ U _ h0 hU, piece_of _ U _ h0 hU]
  exact weakOn_range (h.φ m I U) _ _ (h.φ m I ⟨t.inf id, h0⟩) (hw _ hU) (h.φ_natural m I (incl hU))

/-- **Weak invariance of the rigid quotient** under a morphism weak on all rigid sections of the block. -/
theorem weq_rQuotMapH_of_weak
    (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (h.φ m I V)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rQuotMapH h d I U) :=
  weq_rQuotMapH h d I U (hw U subset_rfl) (hw (zeroRS m) (zeroRS_le m U)) (weakOn_rUnion d I U h hw)

end RigS

variable {G G' : GradedGamma.{u}} {n k : ℕ} (I : Vec n) (S : RS n) (ds : Fin k → (FinPt.of n ⟶ FinPt.of 1))

/-- **The product of the singleton structural lifts.** -/
def singProd (X : RigS G) :
    (X.sec n I).obj S ⟶ sprodU fun t => (X.sec 1 (MonoidGamma.push (ds t) I)).obj (imageRS (ds t) I S) :=
  sprodLiftU fun t => X.lift (ds t) I S

variable {X : RigS G} {Y : RigS G'} (h : RigSHom X Y)

/-- **Naturality of the singleton product.** -/
theorem singProd_natural :
    h.φ n I S ≫ singProd I S ds Y =
      singProd I S ds X ≫ sprodMapU fun t => h.φ 1 (MonoidGamma.push (ds t) I) (imageRS (ds t) I S) := by
  rw [singProd, singProd, comp_sprodLiftU, sprodLift_compU]
  congr 1
  funext t
  exact (h.φ_lift (ds t) I S).symm

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
