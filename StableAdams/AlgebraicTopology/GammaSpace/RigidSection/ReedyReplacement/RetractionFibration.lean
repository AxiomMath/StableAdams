module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.IsReedyReplacementZeroSection
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.TrivialClasses
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Standard consequences of Reedy fibrancy and Reedy cofibrancy on `𝓕(𝐧)`

Clause (3) of `rigid-section-reedy-replacement` follows from clause (2):

* `cof_app_of_reedyCof` (generic, any Reedy category, any model category): a Reedy cofibration is an objectwise
  cofibration (`f_x = λ_x(f) ∘ inl`, with `inl` a cobase change of the lower relative latching maps);
* `exists_lift_retr`, **`hasLiftingProperty_retr`**: on the actual rigid category `𝓕(𝐧)`, if every matching map
  `F(V) → M_V F` lifts against `i`, so does every retraction `F(S) → F(T)`. The proof is the inductive lifting
  argument: a compatible family `B → F(V)` on all `V ⊆ S` is built by induction on `|V∖0|` (`Fam`, `famStep`,
  `famAll`). On subsets of `T` it is forced by `b`; at a new `V` the lower family gives a map into `M_V F` (`coneAt`),
  which is lifted through `F(V) → M_V F` (`liftAt`);
* `matchMap_rlp_of_reedyFib`: Reedy fibrancy (relative matching maps to the terminal diagram) gives Kan matching maps;
* **`fibration_retr_of_reedyFib`**: in a Reedy fibrant `𝓕(𝐧)`-diagram every retraction, in particular every projection
  `π_I^S : F(S) → F({0})`, is a Kan fibration;
* **`IsRigidReedyReplacement.ofReedy`**: the base clauses (1) and the Reedy clauses (2) imply the whole contract,
  including clause (3).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Reedy
  StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u u' v'

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

section Generic

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
  {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C] [ModelCategory C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small


/-- **Reedy cofibrations are objectwise cofibrations.** -/
theorem cof_app_of_reedyCof {F G : R ⥤ C} (f : F ⟶ G) (h : reedyCof r C f) (x : R) : cofibrations C (f.app x) := by
  rw [← inl_relLatch r f x]
  refine (cofibrations C).comp_mem _ _ ?_ (h x)
  rw [cofibrations_eq_llp]
  exact inl_mem_llp r f _ x fun s _ => cofibrations_eq_llp (C := C) ▸ h s


end Generic


variable {n : ℕ}

theorem retr_comp' {S T U : RS n} (h1 : T.carrier ⊆ S.carrier) (h2 : U.carrier ⊆ T.carrier) :
    (retr h1 : S ⟶ T) ≫ retr h2 = retr (h2.trans h1) :=
  RigidSubset.hom_ext (by
    change T.carrier ∩ U.carrier = U.carrier
    exact Finset.inter_eq_right.2 h2)

theorem retr_rfl (S : RS n) : (retr (subset_refl S.carrier) : S ⟶ S) = 𝟙 S := RigidSubset.hom_ext rfl

theorem eq_retr_of_inverse {V W : RS n} (f : V ⟶ W) (hf : (inverse : MorphismProperty (RS n)) f) :
    f = retr (show W.carrier ⊆ V.carrier from (hf : f.supp = W.carrier) ▸ f.le_src) :=
  RigidSubset.hom_ext hf

theorem deg_le_of_subset {V W : RS n} (h : W.carrier ⊆ V.carrier) : RigidSubset.deg W ≤ RigidSubset.deg V :=
  Finset.card_le_card (Finset.erase_subset_erase _ h)

/-! ### Retractions of Reedy fibrant rigid-subset diagrams lift -/

section Lift

variable (F : RS n ⥤ SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B)
  {S T : RS n} (hTS : T.carrier ⊆ S.carrier) (a : A ⟶ F.obj S) (b : B ⟶ F.obj T)

theorem tgt_subset {V : RS n} (b' : MatchObj (inverse : MorphismProperty (RS n)) V) : b'.tgt.carrier ⊆ V.carrier :=
  (b'.inv : b'.hom.supp = b'.tgt.carrier) ▸ b'.hom.le_src

/-- A compatible family of maps `B → F(V)` for `V ⊆ S` of degree `< k`. -/
structure Fam (k : ℕ) where
  g : ∀ V : RS n, RigidSubset.deg V < k → V.carrier ⊆ S.carrier → (B ⟶ F.obj V)
  hi : ∀ V hV hVS, i ≫ g V hV hVS = a ≫ F.map (retr hVS)
  hc : ∀ V W hV hW hVS hWS (hWV : W.carrier ⊆ V.carrier), g V hV hVS ≫ F.map (retr hWV) = g W hW hWS
  hT : ∀ V hV hVS (hVT : V.carrier ⊆ T.carrier), g V hV hVS = b ≫ F.map (retr hVT)

variable {F i hTS a b}

/-- The induced map into the matching object. -/
noncomputable def coneAt {k : ℕ} (P : Fam F i (S := S) (T := T) a b k) (V : RS n) (hV : RigidSubset.deg V = k)
    (hVS : V.carrier ⊆ S.carrier) : B ⟶ matchF (rsReedy n) F V :=
  limit.lift (matchDiag (rsReedy n) (le_refl ((rsReedy n).deg V)) ⋙ restr (rsReedy n) F ((rsReedy n).deg V))
    { pt := B
      π :=
        { app := fun b' => P.g b'.tgt (hV ▸ MatchObj.deg_lt (r := rsReedy n) b') ((tgt_subset b').trans hVS)
          naturality := fun b1 b2 f => by
            change 𝟙 _ ≫ P.g b2.tgt _ _ = P.g b1.tgt _ _ ≫ F.map f.hom
            rw [Category.id_comp, eq_retr_of_inverse f.hom f.inv, P.hc] } }

theorem coneAt_π {k : ℕ} (P : Fam F i (S := S) (T := T) a b k) (V : RS n) (hV : RigidSubset.deg V = k)
    (hVS : V.carrier ⊆ S.carrier) (b' : MatchObj (inverse : MorphismProperty (RS n)) V) :
    coneAt P V hV hVS ≫ matchπ (rsReedy n) (restr (rsReedy n) F ((rsReedy n).deg V)) le_rfl b' =
      P.g b'.tgt (hV ▸ MatchObj.deg_lt (r := rsReedy n) b') ((tgt_subset b').trans hVS) :=
  limit.lift_π _ _

theorem coneAt_sq {k : ℕ} (P : Fam F i (S := S) (T := T) a b k) (V : RS n) (hV : RigidSubset.deg V = k)
    (hVS : V.carrier ⊆ S.carrier) :
    (a ≫ F.map (retr hVS)) ≫ matchMap (rsReedy n) F V = i ≫ coneAt P V hV hVS := by
  refine matching_hom_ext (rsReedy n) _ le_rfl fun b' => ?_
  rw [Category.assoc, Category.assoc, matchMap_matchπ, Category.assoc, coneAt_π, P.hi,
    eq_retr_of_inverse b'.hom b'.inv, ← F.map_comp, retr_comp']

variable (hm : ∀ V : RS n, HasLiftingProperty i (matchMap (rsReedy n) F V))
include hm

/-- The chosen lift at a new subset. -/
noncomputable def liftAt {k : ℕ} (P : Fam F i (S := S) (T := T) a b k) (V : RS n) (hV : RigidSubset.deg V = k)
    (hVS : V.carrier ⊆ S.carrier) : (CommSq.mk (coneAt_sq P V hV hVS)).LiftStruct :=
  haveI := hm V
  Classical.choice (CommSq.HasLift.exists_lift (sq := CommSq.mk (coneAt_sq P V hV hVS)))

variable (sq : a ≫ F.map (retr hTS) = i ≫ b)

/-- The value of the extended family. -/
noncomputable def gNext {k : ℕ} (P : Fam F i (S := S) (T := T) a b k) (V : RS n)
    (hV : RigidSubset.deg V < k + 1) (hVS : V.carrier ⊆ S.carrier) : B ⟶ F.obj V :=
  if hVT : V.carrier ⊆ T.carrier then b ≫ F.map (retr hVT)
  else if hk : RigidSubset.deg V < k then P.g V hk hVS
  else (liftAt hm P V (by omega) hVS).l

theorem gNext_lt_eq {k : ℕ} (P : Fam F i (S := S) (T := T) a b k) (V : RS n) (hk : RigidSubset.deg V < k)
    (hVS : V.carrier ⊆ S.carrier) (h : RigidSubset.deg V < k + 1) : gNext hm P V h hVS = P.g V hk hVS := by
  unfold gNext
  by_cases hVT : V.carrier ⊆ T.carrier
  · rw [dite_eq_left_of_eq_true (eq_true hVT), P.hT V hk hVS hVT]
  · rw [dite_eq_right_of_eq_false (eq_false hVT), dite_eq_left_of_eq_true (eq_true hk)]

include sq in
/-- **The inductive step.** -/
noncomputable def famStep {k : ℕ} (P : Fam F i (S := S) (T := T) a b k) : Fam F i (S := S) (T := T) a b (k + 1) where
  g := gNext hm P
  hi V hV hVS := by
    unfold gNext
    by_cases hVT : V.carrier ⊆ T.carrier
    · rw [dite_eq_left_of_eq_true (eq_true hVT), ← Category.assoc, ← sq, Category.assoc, ← F.map_comp, retr_comp']
    · rw [dite_eq_right_of_eq_false (eq_false hVT)]
      by_cases hk : RigidSubset.deg V < k
      · rw [dite_eq_left_of_eq_true (eq_true hk), P.hi]
      · rw [dite_eq_right_of_eq_false (eq_false hk)]
        exact (liftAt hm P V (by omega) hVS).fac_left
  hc V W hV hW hVS hWS hWV := by
    by_cases hVT : V.carrier ⊆ T.carrier
    · unfold gNext
      rw [dite_eq_left_of_eq_true (eq_true hVT), dite_eq_left_of_eq_true (eq_true (hWV.trans hVT)), Category.assoc, ← F.map_comp, retr_comp']
    by_cases hk : RigidSubset.deg V < k
    · have hWk : RigidSubset.deg W < k := lt_of_le_of_lt (deg_le_of_subset hWV) hk
      rw [gNext_lt_eq hm P V hk hVS, gNext_lt_eq hm P W hWk hWS, P.hc]
    by_cases hWVe : W = V
    · subst hWVe
      rw [show (retr hWV : W ⟶ W) = 𝟙 W from RigidSubset.hom_ext rfl, F.map_id, Category.comp_id]
    have hWk : RigidSubset.deg W < k := by
      have hss : W.carrier ⊂ V.carrier :=
        ⟨hWV, fun h' => hWVe (RigidSubset.ext (Finset.Subset.antisymm hWV h'))⟩
      have := deg_lt_of_ssubset hss
      omega
    rw [gNext_lt_eq hm P W hWk hWS]
    let b' : MatchObj (inverse : MorphismProperty (RS n)) V :=
      ⟨W, retr hWV, rfl, fun hid => hWVe (by cases hid; rfl)⟩
    have hb : F.map (retr hWV) = F.map b'.hom := rfl
    unfold gNext
    rw [dite_eq_right_of_eq_false (eq_false hVT), dite_eq_right_of_eq_false (eq_false hk), hb, ← matchMap_matchπ (rsReedy n) F V b', ← Category.assoc,
      (liftAt hm P V (by omega) hVS).fac_right, coneAt_π]
  hT V hV hVS hVT := by
    unfold gNext
    rw [dite_eq_left_of_eq_true (eq_true hVT)]

/-- The base family (empty). -/
def famZero : Fam F i (S := S) (T := T) a b 0 where
  g _ hV _ := absurd hV (Nat.not_lt_zero _)
  hi _ hV _ := absurd hV (Nat.not_lt_zero _)
  hc _ _ hV _ _ _ _ := absurd hV (Nat.not_lt_zero _)
  hT _ hV _ _ := absurd hV (Nat.not_lt_zero _)

include sq in
/-- The families in every degree. -/
noncomputable def famAll : ∀ k, Fam F i (S := S) (T := T) a b k
  | 0 => famZero
  | k + 1 => famStep hm sq (famAll k)

include sq in
/-- **The lift.** -/
theorem exists_lift_retr : ∃ l : B ⟶ F.obj S, i ≫ l = a ∧ l ≫ F.map (retr hTS) = b := by
  let P := famAll hm sq (RigidSubset.deg S + 1)
  refine ⟨P.g S (Nat.lt_succ_self _) (subset_refl _), ?_, ?_⟩
  · rw [P.hi, retr_rfl, F.map_id, Category.comp_id]
  · rw [P.hc S T (Nat.lt_succ_self _) (lt_of_le_of_lt (deg_le_of_subset hTS) (Nat.lt_succ_self _))
      (subset_refl _) hTS hTS, P.hT T _ hTS (subset_refl _), retr_rfl, F.map_id, Category.comp_id]

end Lift

/-- **Retractions of a rigid-subset diagram whose matching maps lift against `i` lift against `i`.** -/
theorem hasLiftingProperty_retr (F : RS n ⥤ SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B)
    (hm : ∀ V : RS n, HasLiftingProperty i (matchMap (rsReedy n) F V)) {S T : RS n}
    (hTS : T.carrier ⊆ S.carrier) : HasLiftingProperty i (F.map (retr hTS)) :=
  ⟨fun {a b} sq => by
    obtain ⟨l, h1, h2⟩ := exists_lift_retr hm sq.w
    exact ⟨⟨⟨l, h1, h2⟩⟩⟩⟩


attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

/-- The matching object of a diagram of terminal objects is terminal. -/
def isTerminalMatchF_of {F : RS n ⥤ SSet.{u}} (hF : ∀ V, IsTerminal (F.obj V)) (V : RS n) :
    IsTerminal (matchF (rsReedy n) F V) :=
  IsTerminal.ofUniqueHom
    (fun Y => limit.lift (matchDiag (rsReedy n) (le_refl ((rsReedy n).deg V)) ⋙ restr (rsReedy n) F ((rsReedy n).deg V))
      { pt := Y
        π := { app := fun b' => (hF b'.tgt).from Y
               naturality := fun _ b2 _ => (hF b2.tgt).hom_ext _ _ } })
    (fun _ _ => matching_hom_ext (rsReedy n) _ le_rfl fun b' => (hF b'.tgt).hom_ext _ _)

/-- **Reedy fibrancy gives Kan matching maps.** -/
theorem matchMap_rlp_of_reedyFib (F : RS n ⥤ SSet.{u})
    (h : Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from F)) (V : RS n) :
    SSet.modelCategoryQuillen.J.rlp (matchMap (rsReedy n) F V) := by
  have hT : ∀ W, IsTerminal ((⊤_ (RS n ⥤ SSet.{u})).obj W) := fun W =>
    IsTerminal.isTerminalObj ((evaluation (RS n) SSet.{u}).obj W) (⊤_ (RS n ⥤ SSet.{u})) terminalIsTerminal
  have hiso : IsIso (matchMap (rsReedy n) (⊤_ (RS n ⥤ SSet.{u})) V) :=
    KanLim.isIso_of_isTerminal (hT V) (isTerminalMatchF_of hT V) _
  have := (SSet.modelCategoryQuillen.fibration_iff _).1 ((fibration_iff _).2 (h V))
  rw [← KanLim.J_rlp_comp_iso_iff _ (pullback.snd _ _)] at this
  rwa [relMatch_snd] at this

/-- **In a Reedy fibrant `𝓕(𝐧)`-diagram every retraction is a Kan fibration.** -/
theorem fibration_retr_of_reedyFib (F : RS n ⥤ SSet.{u})
    (h : Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from F)) {S T : RS n}
    (hTS : T.carrier ⊆ S.carrier) : fibrations SSet.{u} (F.map (retr hTS)) := by
  rw [← fibration_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  exact hasLiftingProperty_retr F i (fun V => matchMap_rlp_of_reedyFib F h V i hi) hTS

/-- **Clauses (1) and (2) imply the whole contract**, including clause (3). -/
theorem IsRigidReedyReplacement.ofReedy (R : RigSObj.{u} ⥤ RigSObj.{u}) (η : 𝟭 RigSObj.{u} ⟶ R)
    (base_fibrant : ∀ A, StableAdams.SectionedFibrationClassification.BFGamma.BFFib (terminal.from (R.obj A).X.zeroGamma))
    (base_cof : ∀ A, StableAdams.SectionedFibrationClassification.BFGamma.BFCof (RigSHom.zeroNat (show RigSHom A.X (R.obj A).X from η.app A)))
    (base_weak : ∀ A, StableAdams.SectionedFibrationClassification.BFGamma.BFWeak (RigSHom.zeroNat (show RigSHom A.X (R.obj A).X from η.app A)))
    (reedy_fibrant : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n),
      Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from ((R.obj A).X.sec n I)))
    (reedy_cof : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n),
      Reedy.reedyCof (r := rsReedy n) (C := SSet.{u}) (secNat (η.app A) n I))
    (reedy_weak : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n), Reedy.reedyW (C := SSet.{u}) (secNat (η.app A) n I)) :
    IsRigidReedyReplacement R η where
  base_fibrant := base_fibrant
  base_cof := base_cof
  base_weak := base_weak
  reedy_fibrant := reedy_fibrant
  reedy_cof := reedy_cof
  reedy_weak := reedy_weak
  proj_fib A n I S := fibration_retr_of_reedyFib _ (reedy_fibrant A n I) (zeroRS_le n S)
  eta_cof A n I S := cof_app_of_reedyCof (rsReedy n) (secNat (η.app A) n I) (reedy_cof A n I) S
  eta_weak A n I S := reedy_weak A n I S

end StableAdams.ArithmeticFractureSquare.RigidReedyU
