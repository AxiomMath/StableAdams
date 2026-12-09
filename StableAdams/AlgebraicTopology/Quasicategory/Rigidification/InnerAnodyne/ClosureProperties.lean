module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ClosureProperties
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.CellAttachment
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closure of homwise anodyne maps under isomorphisms, retracts and `ℕ`-compositions

`HomAnod g`: every hom map of `𝔖 g` is anodyne.

* `homAnod_iso_comp`: precomposition with an isomorphism;
* `homAnod_of_retract`: retracts;
* `homAnod_chain`: if `F : ℕ ⥤ SSet` has mono colimit legs and homwise anodyne steps, the leg
  `F 0 ⟶ colim F` is homwise anodyne (the homs of `𝔖(colim F)` are the union of the images of
  the homs of `𝔖(F n)`, `lift_word`);
* **`homAnod_of_innerAnodyne_of_cells`**: if every pushout of a coproduct of inner horn inclusions is
  homwise anodyne, so is every inner anodyne extension (Mathlib's
  `innerAnodyneExtensions_eq_retracts_transfiniteCompositionsOfShape`).
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

lemma rH_rfl {X Y : SSet.{u}} (g : X ⟶ Y) (a b : X _⦋0⦌) :
    rH g (a := a) (b := b) rfl rfl = (rigMap g).map (Rig.mk a) (Rig.mk b) := by
  unfold rH
  change (rigMap g).map (Rig.mk a) (Rig.mk b) ≫ 𝟙 _ = _
  exact Category.comp_id _

lemma homAnod_iff_rH {X Y : SSet.{u}} (g : X ⟶ Y) :
    HomAnod g ↔ ∀ a b : X _⦋0⦌, anodyneExtensions (rH g (a := a) (b := b) rfl rfl) := by
  unfold HomAnod
  simp only [rH_rfl]
  exact Iff.rfl

/-- `rH` along an isomorphism is an isomorphism. -/
lemma isIso_rH {X Y : SSet.{u}} (e : X ≅ Y) {a b : X _⦋0⦌} {a' b' : Y _⦋0⦌}
    (ha : e.hom.app _ a = a') (hb : e.hom.app _ b = b') : IsIso (rH e.hom ha hb) := by
  have ha' : e.inv.app _ a' = a := by rw [← ha]; exact congrArg (fun g => g.app _ a) e.hom_inv_id
  have hb' : e.inv.app _ b' = b := by rw [← hb]; exact congrArg (fun g => g.app _ b) e.hom_inv_id
  refine ⟨rH e.inv ha' hb', ?_, ?_⟩
  · rw [← rH_comp e.hom e.inv ha hb ha' hb' (by rw [e.hom_inv_id]; rfl) (by rw [e.hom_inv_id]; rfl),
      rH_congr e.hom_inv_id _ _ rfl rfl, rH_id]
  · have ha'' : e.hom.app _ a = a' := ha
    rw [← rH_comp e.inv e.hom ha' hb' ha hb (by rw [e.inv_hom_id]; rfl) (by rw [e.inv_hom_id]; rfl),
      rH_congr e.inv_hom_id _ _ rfl rfl, rH_id]

lemma homAnod_iso_comp {X X' Y : SSet.{u}} (e : X' ≅ X) {g : X ⟶ Y} (hg : HomAnod g) :
    HomAnod (e.hom ≫ g) := by
  rw [homAnod_iff_rH]
  intro a b
  rw [rH_comp e.hom g rfl rfl rfl rfl rfl rfl]
  have := isIso_rH e (a := a) (b := b) rfl rfl
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (rH_anod hg rfl rfl)

/-! ### Retracts -/

/-- **Homwise anodyne maps are stable under retracts.** -/
theorem homAnod_of_retract {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (h : RetractArrow f g) (hg : HomAnod g) : HomAnod f := by
  rw [homAnod_iff_rH]
  intro a b
  have wi : h.i.left ≫ g = f ≫ h.i.right := h.i.w
  have wr : h.r.left ≫ f = g ≫ h.r.right := h.r.w
  have hl : h.i.left ≫ h.r.left = 𝟙 A := h.left.retract
  have hr : h.i.right ≫ h.r.right = 𝟙 B := h.right.retract
  have eL : ∀ x, h.r.left.app _ (h.i.left.app _ x) = x := fun x =>
    congrArg (fun k => k.app (op ⦋0⦌) x) hl
  have eR : ∀ x, h.r.right.app _ (h.i.right.app _ x) = x := fun x =>
    congrArg (fun k => k.app (op ⦋0⦌) x) hr
  have ew : ∀ x, g.app _ (h.i.left.app _ x) = h.i.right.app _ (f.app _ x) := fun x =>
    congrArg (fun k => k.app (op ⦋0⦌) x) wi
  refine MorphismProperty.of_retract (P := anodyneExtensions)
    (g := rH g (a := h.i.left.app _ a) (b := h.i.left.app _ b) rfl rfl) ?_ (rH_anod hg rfl rfl)
  refine
    { i := CategoryTheory.Arrow.homMk (rH h.i.left rfl rfl) (rH h.i.right (ew a).symm (ew b).symm) ?_
      r := CategoryTheory.Arrow.homMk (rH h.r.left (eL a) (eL b))
        (rH h.r.right (by rw [ew, eR]) (by rw [ew, eR])) ?_
      retract := ?_ }
  · change rH h.i.left rfl rfl ≫ rH g rfl rfl = rH f rfl rfl ≫ rH h.i.right _ _
    rw [← rH_comp _ _ _ _ _ _ rfl rfl, ← rH_comp _ _ _ _ _ _ (ew a).symm (ew b).symm]
    exact rH_congr wi _ _ _ _
  · change rH h.r.left (eL a) (eL b) ≫ rH f rfl rfl = rH g rfl rfl ≫ rH h.r.right _ _
    rw [← rH_comp _ _ _ _ _ _ (by change f.app _ (h.r.left.app _ _) = _; rw [eL])
        (by change f.app _ (h.r.left.app _ _) = _; rw [eL]),
      ← rH_comp _ _ _ _ _ _ (by change h.r.right.app _ (g.app _ _) = _; rw [ew, eR])
        (by change h.r.right.app _ (g.app _ _) = _; rw [ew, eR])]
    exact rH_congr wr _ _ _ _
  · refine CategoryTheory.Arrow.hom_ext _ _ ?_ ?_
    · change rH h.i.left rfl rfl ≫ rH h.r.left (eL a) (eL b) = 𝟙 _
      rw [← rH_comp _ _ _ _ _ _ (eL a) (eL b), rH_congr hl _ _ rfl rfl]; exact rH_id
    · change rH h.i.right (ew a).symm (ew b).symm ≫ rH h.r.right (by rw [ew, eR]) (by rw [ew, eR]) = 𝟙 _
      rw [← rH_comp _ _ _ _ _ _ (eR _) (eR _), rH_congr hr _ _ rfl rfl]; exact rH_id

/-! ### `ℕ`-indexed compositions -/

/-- `arrowIso_range_le` along an equation. -/
noncomputable def arrowIso_range_le' {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C)
    [Mono f] [Mono g] (e : f ≫ g = k) :
    CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk (Subcomplex.homOfLE
      (show Subcomplex.range k ≤ Subcomplex.range g by
        subst e; rintro U _ ⟨a, rfl⟩; exact ⟨f.app U a, rfl⟩)) := by
  subst e
  exact arrowIso_range_le f g

lemma rH_app_rz {X Y : SSet.{u}} (g : X ⟶ Y) {q : ℕ} {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (ha : g.app _ x = x') (hb : g.app _ y = y')
    (w : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig X) (Rig.mk y)).obj (op ⦋q⦌))
    (l : List (NB Y q)) (h1 : Chn (g.app _ x) (g.app _ y) l) (h2 : Chn x' y' l)
    (hw : ((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) w = rz l _ _ h1) :
    (rH g ha hb).app (op ⦋q⦌) w = rz l x' y' h2 := by
  subst ha hb
  rw [rH_rfl]
  exact hw

lemma anod_rH_transport {X Y : SSet.{u}} (g : X ⟶ Y) {a b a' b' : X _⦋0⦌} (ea : a' = a)
    (eb : b' = b) {y₁ y₂ : Y _⦋0⦌} (ha : g.app _ a' = y₁) (hb : g.app _ b' = y₂)
    (h : anodyneExtensions (rH g ha hb)) :
    anodyneExtensions (rH g (a := a) (b := b) (ea ▸ ha) (eb ▸ hb)) := by
  subst ea eb
  exact h

section ChainN

variable (F : ℕ ⥤ SSet.{u}) (c : Cocone F) (hc : IsColimit c)

/-- The image of a vertex of `F 0` in `F n`. -/
abbrev av (n : ℕ) (a : (F.obj 0) _⦋0⦌) : (F.obj n) _⦋0⦌ :=
  (F.map (homOfLE (Nat.zero_le n))).app _ a

lemma av_zero (a : (F.obj 0) _⦋0⦌) : av F 0 a = a := by
  unfold av
  rw [show (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0) = 𝟙 _ from Subsingleton.elim _ _, F.map_id]
  rfl

lemma av_leg (n : ℕ) (a : (F.obj 0) _⦋0⦌) : (c.ι.app n).app _ (av F n a) = (c.ι.app 0).app _ a :=
  congrArg (fun k => k.app _ a) (c.w (homOfLE (Nat.zero_le n)))

lemma av_succ (n : ℕ) (a : (F.obj 0) _⦋0⦌) :
    (F.map (homOfLE n.le_succ)).app _ (av F n a) = av F (n + 1) a := by
  exact (congrArg (fun k => k.app (op ⦋0⦌) a)
    (F.map_comp (homOfLE (Nat.zero_le n)) (homOfLE n.le_succ))).symm

lemma leg_range (n N : ℕ) (hnN : n ≤ N) (m : ℕ) (z : (F.obj n) _⦋m⦌) :
    (c.ι.app n).app _ z ∈ Set.range ((c.ι.app N).app (op ⦋m⦌)) :=
  ⟨(F.map (homOfLE hnN)).app _ z, congrArg (fun k => k.app _ z) (c.w (homOfLE hnN))⟩

variable (a b : (F.obj 0) _⦋0⦌)

/-- The hom of the colimit between the images of `a`, `b`. -/
abbrev HY : SSet.{u} := EnrichedCategory.Hom (V := SSet.{u})
  (Rig.mk ((c.ι.app 0).app _ a) : Rig c.pt) (Rig.mk ((c.ι.app 0).app _ b))

/-- The image of the homs of `𝔖(F n)`. -/
noncomputable def Sn (n : ℕ) : (HY F c a b).Subcomplex :=
  Subcomplex.range (rH (c.ι.app n) (av_leg F c n a) (av_leg F c n b))

variable [hm : ∀ n : ℕ, Mono (c.ι.app n)] [hm' : ∀ n : ℕ, Mono (F.map (homOfLE (Nat.le_succ n)))]

lemma step_eq (n : ℕ) :
    rH (F.map (homOfLE n.le_succ)) (av_succ F n a) (av_succ F n b) ≫
      rH (c.ι.app (n + 1)) (av_leg F c (n + 1) a) (av_leg F c (n + 1) b) =
      rH (c.ι.app n) (av_leg F c n a) (av_leg F c n b) := by
  rw [← rH_comp _ _ _ _ _ _
    ((congrArg (fun k => k.app _ (av F n a)) (c.w (homOfLE n.le_succ))).trans (av_leg F c n a))
    ((congrArg (fun k => k.app _ (av F n b)) (c.w (homOfLE n.le_succ))).trans (av_leg F c n b))]
  exact rH_congr (c.w (homOfLE n.le_succ)) _ _ _ _

lemma Sn_mono : Monotone (Sn F c a b) := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold Sn
  rw [← step_eq F c a b n]
  rintro U _ ⟨z, rfl⟩
  exact ⟨_, rfl⟩

include hc in
lemma Sn_top : ⨆ n, Sn F c a b n = ⊤ := by
  ext U s
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.top_eq_univ,
    Set.mem_univ, iff_true]
  obtain ⟨q, rfl⟩ := simplex_cases U
  obtain ⟨⟨l, hn, h⟩, rfl⟩ := (nfEquiv q _ _).surjective s
  have hlift : ∀ l : List (NB c.pt q), ∃ N, ∀ bd ∈ l, bd.τ ∈ Set.range ((c.ι.app N).app _) := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
    | cons bd l ih =>
      obtain ⟨N, hN⟩ := ih
      have hcm := isColimitOfPreserves ((evaluation _ _).obj (op ⦋bd.m + 1⦌)) hc
      obtain ⟨n, z, hz⟩ := Types.jointly_surjective_of_isColimit hcm bd.τ
      refine ⟨max n N, fun bd' hbd' => ?_⟩
      rcases List.mem_cons.1 hbd' with rfl | hbd'
      · rw [← hz]
        exact leg_range F c n _ (le_max_left _ _) _ z
      · obtain ⟨z', hz'⟩ := hN bd' hbd'
        rw [← hz']
        exact leg_range F c N _ (le_max_right _ _) _ z'
  obtain ⟨N, hN⟩ := hlift l
  have h1 : Chn ((c.ι.app N).app _ (av F N a)) ((c.ι.app N).app _ (av F N b)) l := by
    rw [av_leg, av_leg]; exact h
  obtain ⟨w, hw⟩ := lift_word (c.ι.app N) l (av F N a) (av F N b) h1 hN
  exact ⟨N, w, rH_app_rz _ _ _ w l h1 h hw⟩

include hc in
/-- **The leg `F 0 ⟶ colim F` of an `ℕ`-chain with mono legs and homwise anodyne steps is
homwise anodyne.** -/
theorem homAnod_chain (hstep : ∀ n : ℕ, HomAnod (F.map (homOfLE (Nat.le_succ n)))) :
    HomAnod (c.ι.app 0) := by
  rw [homAnod_iff_rH]
  intro a b
  have h0 := anod_chain (Sn F c a b) (Sn_mono F c a b) (Sn_top F c hc a b) (fun n => by
    refine (anodyneExtensions.arrow_mk_iso_iff (arrowIso_range_le' _ _ _ (step_eq F c a b n))).1 ?_
    exact rH_anod (hstep n) _ _)
  have h1 := (anod_iff_range (rH (c.ι.app 0) (av_leg F c 0 a) (av_leg F c 0 b))).2 h0
  exact anod_rH_transport _ (av_zero F a) (av_zero F b) _ _ h1

end ChainN

/-! ### Inner anodyne extensions -/

/-- **Reduction to cell attachments**: if every pushout of a coproduct of inner horn inclusions
is homwise anodyne under `𝔖`, so is every inner anodyne extension. -/
theorem homAnod_of_innerAnodyne_of_cells
    (hP : ∀ {A B : SSet.{u}} (f : A ⟶ B), (MorphismProperty.coproducts.{u}
      innerHornInclusions.{u}).pushouts f → HomAnod f)
    {A B : SSet.{u}} (f : A ⟶ B) (hf : innerAnodyneExtensions f) : HomAnod f := by
  rw [innerAnodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hf
  obtain ⟨Z, W, g, hr, ⟨tc⟩⟩ := hf
  refine homAnod_of_retract hr ?_
  rw [← tc.fac]
  refine homAnod_iso_comp tc.isoBot.symm ?_
  have hmono : ∀ n, Mono (tc.incl.app n) := fun n => by
    letI : OrderBot (Set.Ici n) := Set.Ici.orderBot
    have h := (tc.ofLE pushouts_le_inner).ici n
    have : innerFibrations.llp (tc.incl.app n) :=
      MorphismProperty.transfiniteCompositionsOfShape_le innerFibrations.llp (Set.Ici n) _ ⟨h⟩
    exact KanQuillen.anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ this)
  have hmono' : ∀ n : ℕ, Mono (tc.F.map (homOfLE (Nat.le_succ n))) := fun n =>
    KanQuillen.anodyneExtensions_le_monomorphisms _
      (innerAnodyneExtensions_le _ (pushouts_le_inner _ (tc.map_mem n (not_isMax n))))
  exact homAnod_chain (hm := hmono) (hm' := hmono') tc.F (Cocone.mk _ tc.incl) tc.isColimit
    (fun n => hP _ (tc.map_mem n (not_isMax n)))

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
