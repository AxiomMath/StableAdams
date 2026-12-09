module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Idempotents
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.IsReedyReplacementZeroSection
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.RetractionFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Latching objects of rigid-subset diagrams; levelwise monos are Reedy cofibrations

For any diagram `G : 𝓕(𝐧) ⥤ sSet` on the rigid-subset category, the images of the inclusions `G(T) → G(S)` are the
fixed sets of the rigid idempotents, which multiply by intersection; two simplices of `G(S)` coming from `T` and `T'`
come compatibly from `T ∩ T'` (`meet_factor`). Hence:

* every latching map `L_S G → G(S)` is injective (`latchMap_injective`, `latchMap_mono`);
* for a levelwise mono `f : F → G`, the latching square `L_S F → F(S), L_S G → G(S)` is a pullback
  (`latch_isPullback`);
* so, `sSet` being adhesive (Mathlib `IsPushout.desc_mono_of_isPullback`), every relative latching map is mono
  (`relLatch_mono`), and **`reedyCof_of_mono`**: levelwise monomorphisms are Reedy cofibrations on `𝓕(𝐧)`.

This is the latching acyclic-cofibration input of `rigid-section-reedy-replacement` for a map that is levelwise a
trivial cofibration; no freeness or symmetric-action hypothesis is involved.
-/

open CategoryTheory Limits HomotopicalAlgebra StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections Reedy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Latch

variable {n : ℕ}

/-- `G(g)` on simplices. -/
abbrev gp (G : RS n ⥤ SSet.{u}) {T T' : RS n} (g : T ⟶ T') {K : SimplexCategoryᵒᵖ} (x : (G.obj T).obj K) :
    (G.obj T').obj K :=
  (G.map g).app K x

theorem gp_comp (G : RS n ⥤ SSet.{u}) {T T' T'' : RS n} (g : T ⟶ T') (h : T' ⟶ T'') {K : SimplexCategoryᵒᵖ}
    (x : (G.obj T).obj K) : gp G h (gp G g x) = gp G (g ≫ h) x := by
  simp only [gp, CategoryTheory.Functor.map_comp]
  rfl

theorem gp_id (G : RS n ⥤ SSet.{u}) (T : RS n) {K : SimplexCategoryᵒᵖ} (x : (G.obj T).obj K) :
    gp G (𝟙 T) x = x := by
  simp only [gp, CategoryTheory.Functor.map_id]
  rfl

variable {S : RS n}

/-- Latching objects of `S`: proper inclusions `T ⊊ S`. -/
abbrev LO (S : RS n) := LatchObj (direct : MorphismProperty (RS n)) S

theorem hle (a : LO S) : a.src.carrier ⊆ S.carrier := by
  have h := a.hom.le_tgt
  rw [show a.hom.supp = a.src.carrier from a.dir] at h
  exact h

theorem hom_eq (a : LO S) : a.hom = incl (hle a) := RigidSubset.hom_ext a.dir

theorem incl_retr' {T U : RS n} (h : T.carrier ⊆ U.carrier) : (incl h : T ⟶ U) ≫ retr h = 𝟙 T :=
  RigS.incl_retr_self h

/-- The meet of two latching objects. -/
def meet (a b : LO S) : LO S where
  src := interRS a.src b.src
  hom := incl (Finset.inter_subset_left.trans (hle a))
  dir := rfl
  ne := fun hid => by
    have hd : RigidSubset.deg (interRS a.src b.src) < RigidSubset.deg S :=
      lt_of_le_of_lt (deg_le_of_subset Finset.inter_subset_left) (LatchObj.deg_lt (r := rsReedy n) a)
    obtain ⟨X, hX⟩ := (MorphismProperty.ofHoms_iff _ _).1 hid
    have h1 : interRS a.src b.src = X := congrArg Comma.left hX
    have h2 : S = X := congrArg Comma.right hX
    rw [h1, ← h2] at hd
    exact lt_irrefl _ hd

theorem supp_eq_of {T U : RS n} {f g : T ⟶ U} (h : ∀ x, x ∈ f.supp ↔ x ∈ g.supp) : f = g :=
  RigidSubset.hom_ext (Finset.ext h)

/-- The latching map `meet a b → a`. -/
def meetL (a b : LO S) : meet a b ⟶ a :=
  ⟨incl (show (meet a b).src.carrier ⊆ a.src.carrier from Finset.inter_subset_left), rfl, by
    rw [hom_eq a]
    refine supp_eq_of fun x => ?_
    simp only [comp_supp, incl, meet, interRS, Finset.mem_inter]
    tauto⟩

/-- The latching map `meet a b → b`. -/
def meetR (a b : LO S) : meet a b ⟶ b :=
  ⟨incl (show (meet a b).src.carrier ⊆ b.src.carrier from Finset.inter_subset_right), rfl, by
    rw [hom_eq b]
    refine supp_eq_of fun x => ?_
    simp only [comp_supp, incl, meet, interRS, Finset.mem_inter]
    tauto⟩

theorem fix_of (G : RS n ⥤ SSet.{u}) (a : LO S) {K : SimplexCategoryᵒᵖ} (y : (G.obj a.src).obj K) :
    gp G (retr (hle a) ≫ incl (hle a)) (gp G a.hom y) = gp G a.hom y := by
  rw [gp_comp, hom_eq a, ← Category.assoc, incl_retr', Category.id_comp]

theorem retr_of (G : RS n ⥤ SSet.{u}) (a : LO S) {K : SimplexCategoryᵒᵖ} (y : (G.obj a.src).obj K) :
    gp G (retr (hle a)) (gp G a.hom y) = y := by
  rw [gp_comp, hom_eq a, incl_retr', gp_id]

/-- **Meet lemma.** If `z = G(ι_a) y = G(ι_b) y'`, then `z` comes from `meet a b` compatibly. -/
theorem meet_factor (G : RS n ⥤ SSet.{u}) (a b : LO S) {K : SimplexCategoryᵒᵖ} (y : (G.obj a.src).obj K)
    (y' : (G.obj b.src).obj K) (h : gp G a.hom y = gp G b.hom y') :
    gp G (meetL a b).hom (gp G (retr (hle (meet a b))) (gp G a.hom y)) = y ∧
      gp G (meetR a b).hom (gp G (retr (hle (meet a b))) (gp G a.hom y)) = y' := by
  have hza := fix_of G a y
  have hzb : gp G (retr (hle b) ≫ incl (hle b)) (gp G a.hom y) = gp G a.hom y := by rw [h]; exact fix_of G b y'
  constructor
  · have hE : retr (hle (meet a b)) ≫ (meetL a b).hom = (retr (hle b) ≫ incl (hle b)) ≫ retr (hle a) :=
      supp_eq_of fun x => by
        simp only [comp_supp, incl, retr, meetL, meet, interRS, Finset.mem_inter]
        tauto
    rw [gp_comp, hE, ← gp_comp, hzb, retr_of]
  · have hE : retr (hle (meet a b)) ≫ (meetR a b).hom = (retr (hle a) ≫ incl (hle a)) ≫ retr (hle b) :=
      supp_eq_of fun x => by
        simp only [comp_supp, incl, retr, meetR, meet, interRS, Finset.mem_inter]
        tauto
    rw [gp_comp, hE, ← gp_comp, hza, h, retr_of]

/-! ### Latching objects -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

variable (F G : RS n ⥤ SSet.{u}) (S)

/-- The latching inclusion of `a`. -/
abbrev lι (a : LO S) : F.obj a.src ⟶ latchF (rsReedy n) F S :=
  latchι (rsReedy n) (restr (rsReedy n) F (RigidSubset.deg S)) le_rfl a

theorem latch_surj {K : SimplexCategoryᵒᵖ} (x : (latchF (rsReedy n) F S).obj K) :
    ∃ (a : LO S) (y : (F.obj a.src).obj K), (lι S F a).app K y = x :=
  Types.jointly_surjective _ (isColimitOfPreserves ((evaluation _ _).obj K) (colimit.isColimit _)) x

theorem lι_w {a b : LO S} (m : a ⟶ b) {K : SimplexCategoryᵒᵖ} (y : (F.obj a.src).obj K) :
    (lι S F b).app K (gp F m.hom y) = (lι S F a).app K y := by
  have h := colimit.w (latchDiag (rsReedy n) (le_refl (RigidSubset.deg S)) ⋙
    restr (rsReedy n) F (RigidSubset.deg S)) m
  exact congrArg (fun t => t.app K y) h

theorem latchMap_lι (a : LO S) {K : SimplexCategoryᵒᵖ} (y : (F.obj a.src).obj K) :
    (latchMap (rsReedy n) F S).app K ((lι S F a).app K y) = gp F a.hom y := by
  have h := latchι_latchMap (rsReedy n) F S a
  exact congrArg (fun t => t.app K y) h

/-- **Latching maps of rigid diagrams are injective.** -/
theorem latchMap_injective {K : SimplexCategoryᵒᵖ} : Function.Injective ((latchMap (rsReedy n) G S).app K) := by
  intro x x' hxx
  obtain ⟨a, y, rfl⟩ := latch_surj S G x
  obtain ⟨b, y', rfl⟩ := latch_surj S G x'
  rw [latchMap_lι, latchMap_lι] at hxx
  obtain ⟨h1, h2⟩ := meet_factor G a b y y' hxx
  rw [← h1, lι_w S G (meetL a b), ← h2, lι_w S G (meetR a b)]

instance latchMap_mono : Mono (latchMap (rsReedy n) G S) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 (latchMap_injective S G)

variable {F G}

theorem nat_gp (f : F ⟶ G) {T T' : RS n} (g : T ⟶ T') {K : SimplexCategoryᵒᵖ} (x : (F.obj T).obj K) :
    (f.app T').app K (gp F g x) = gp G g ((f.app T).app K x) := by
  have h : (F.map g ≫ f.app T').app K x = (f.app T ≫ G.map g).app K x := by rw [f.naturality]
  exact h

theorem latchFMap_lι (f : F ⟶ G) (a : LO S) {K : SimplexCategoryᵒᵖ} (y : (F.obj a.src).obj K) :
    (latchFMap (rsReedy n) f S).app K ((lι S F a).app K y) = (lι S G a).app K ((f.app a.src).app K y) := by
  have h := latchι_latchingMap (rsReedy n) (Functor.whiskerLeft (lt (rsReedy n) (RigidSubset.deg S)).ι f) le_rfl a
  exact congrArg (fun t => t.app K y) h

/-- **The latching square of a levelwise mono is a pullback.** -/
theorem latch_isPullback (f : F ⟶ G) [∀ T, Mono (f.app T)] :
    IsPullback (latchMap (rsReedy n) F S) (latchFMap (rsReedy n) f S) (f.app S) (latchMap (rsReedy n) G S) := by
  refine IsPullback.of_forall_isPullback_app fun K => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, fun x₁ y₁ h => latchMap_injective S F h.1, fun x₂ x₃ e => ?_⟩
  · have h := latchMap_comm (rsReedy n) f S
    exact congrArg (fun t => t.app K) h
  · obtain ⟨a, y, rfl⟩ := latch_surj S G x₃
    change (f.app S).app K x₂ = (latchMap (rsReedy n) G S).app K ((lι S G a).app K y) at e
    rw [latchMap_lι] at e
    have hinj : Function.Injective ((f.app S).app K) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance K)
    have hx : gp F (retr (hle a) ≫ incl (hle a)) x₂ = x₂ :=
      hinj (by rw [nat_gp, e, fix_of])
    refine ⟨(lι S F a).app K (gp F (retr (hle a)) x₂), ?_, ?_⟩
    · rw [latchMap_lι, hom_eq a, gp_comp]
      exact hx
    · rw [latchFMap_lι, nat_gp, e, retr_of]

/-- **Every levelwise monomorphism of rigid-subset diagrams has monic relative latching maps.** -/
theorem relLatch_mono (f : F ⟶ G) [∀ T, Mono (f.app T)] : Mono (relLatch (rsReedy n) f S) := by
  have hpb := latch_isPullback S f
  have hpo := IsPushout.of_hasPushout (latchMap (rsReedy n) F S) (latchFMap (rsReedy n) f S)
  have e : relLatch (rsReedy n) f S = hpo.desc (f.app S) (latchMap (rsReedy n) G S) hpb.w := by
    apply pushout.hom_ext
    · rw [inl_relLatch, hpo.inl_desc]
    · rw [inr_relLatch, hpo.inr_desc]
  rw [e]
  exact IsPushout.desc_mono_of_isPullback hpo hpb

/-- **Levelwise monomorphisms are Reedy cofibrations** on the rigid-subset category `𝓕(𝐧)`. -/
theorem reedyCof_of_mono (f : F ⟶ G) [∀ T, Mono (f.app T)] : reedyCof (rsReedy n) SSet.{u} f := fun S =>
  (relLatch_mono S f : Mono _)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Latch
