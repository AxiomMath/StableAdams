module

public import StableAdams.AlgebraicTopology.HomotopyLimit.UnderCategory
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Reconstruction
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.RetractionFibration
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Idempotents
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The matching maps of the homotopy-limit diagram on `𝓕(𝐧)` are Kan fibrations

For `Y : RigC ⥤ sSet` objectwise Kan, the rigid-subset diagram `S ↦ MS Y (𝐧, I, S) = Map_{NB}(N(Under(𝐧,I,S)), R_B Y)`
(`Fd`) has Kan-fibration matching maps (**`matchMap_rlp`**). For a proper retraction `c : S → T` the nerve map
`ic : N(Under T) → N(Under S)` is split by `pc` (`ic_pc`); its image is the fixed subcomplex of the rigid idempotent
(`fixSub`, `ic_mem`), and fixed sets of `T`, `T'` meet in that of `T ∩ T'` (`fixer_meet`, `mem_fixSub_meet`,
`pc_of_mem_meet`). A compatible matching family glues on the union `uSub` of these images (`glue`, `glue_app`,
`glue_proj`: elementwise, independent of the chosen `T`, `gval_indep`); restriction `Map_{NB}(N(Under S), R_B Y) →
Map_{NB}(uSub, R_B Y)` is a Kan fibration (`MapOverL.res_fibration`), whose lift is the required filler.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections Reedy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Match

open SSet StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.MapOver Holim

variable {n : ℕ} (I : Vec n) {S : RS n}

/-- Matching objects of `S`: proper retractions `S → T`. -/
abbrev MO (S : RS n) := MatchObj (inverse : MorphismProperty (RS n)) S

/-- The object `(𝐧, I, T)`. -/
abbrev ob (T : RS n) : RigC.{u} := RigC.mk ⟨n, I, T⟩

theorem hom_eq (c : MO S) : c.hom = retr (tgt_subset c) := RigidSubset.hom_ext c.inv

/-- `N(Under T) → N(Under S)` along the retraction. -/
abbrev ic (c : MO S) : E (ob I c.tgt) ⟶ E (ob I S) := nerveMap (Under.map (rigC I c.hom))

/-- `N(Under S) → N(Under T)` along the inclusion. -/
abbrev pc (c : MO S) : E (ob I S) ⟶ E (ob I c.tgt) := nerveMap (Under.map (rigC I (incl (tgt_subset c))))

theorem nerveMap_under_comp {a b d : RigC.{u}} (f : a ⟶ b) (g : b ⟶ d) :
    nerveMap (Under.map g) ≫ nerveMap (Under.map f) = nerveMap (Under.map (f ≫ g)) := by
  rw [Under.mapComp_eq]; rfl

theorem nerveMap_under_id (a : RigC.{u}) : nerveMap (Under.map (𝟙 a)) = 𝟙 (E a) := by
  rw [Under.mapId_eq]; rfl

theorem ic_pc (c : MO S) : ic I c ≫ pc I c = 𝟙 _ := by
  rw [nerveMap_under_comp, rig_comp, hom_eq c, RigS.incl_retr_self, rig_id, nerveMap_under_id]

/-- The rigid idempotent of `T ⊆ S`, as an endomorphism of `N(Under S)`. -/
abbrev fixer (c : MO S) : E (ob I S) ⟶ E (ob I S) := pc I c ≫ ic I c

theorem fixer_eq (c : MO S) : fixer I c = nerveMap (Under.map (rigC I (c.hom ≫ incl (tgt_subset c)))) := by
  rw [fixer, nerveMap_under_comp, rig_comp]

theorem supp_eq_of {T U : RS n} {f g : T ⟶ U} (h : ∀ x, x ∈ f.supp ↔ x ∈ g.supp) : f = g :=
  RigidSubset.hom_ext (Finset.ext h)

/-- The meet of two matching objects. -/
def meet (c c' : MO S) : MO S where
  tgt := interRS c.tgt c'.tgt
  hom := retr (Finset.inter_subset_left.trans (tgt_subset c))
  inv := rfl
  ne := fun hid => by
    have hd : RigidSubset.deg (interRS c.tgt c'.tgt) < RigidSubset.deg S :=
      lt_of_le_of_lt (deg_le_of_subset Finset.inter_subset_left) (MatchObj.deg_lt (r := rsReedy n) c)
    obtain ⟨X, hX⟩ := (MorphismProperty.ofHoms_iff _ _).1 hid
    have h1 : S = X := congrArg Comma.left hX
    have h2 : interRS c.tgt c'.tgt = X := congrArg Comma.right hX
    rw [h2, ← h1] at hd
    exact lt_irrefl _ hd

/-- The matching map `c → meet c c'`. -/
def meetL (c c' : MO S) : c ⟶ meet c c' :=
  ⟨retr (show (meet c c').tgt.carrier ⊆ c.tgt.carrier from Finset.inter_subset_left), rfl, by
    rw [hom_eq c]
    refine supp_eq_of fun x => ?_
    simp only [comp_supp, RigidSubset.retr, meet, interRS, Finset.mem_inter]
    tauto⟩

/-- The matching map `c' → meet c c'`. -/
def meetR (c c' : MO S) : c' ⟶ meet c c' :=
  ⟨retr (show (meet c c').tgt.carrier ⊆ c'.tgt.carrier from Finset.inter_subset_right), rfl, by
    rw [hom_eq c']
    refine supp_eq_of fun x => ?_
    simp only [comp_supp, RigidSubset.retr, meet, interRS, Finset.mem_inter]
    tauto⟩

theorem fixer_meet (c c' : MO S) : fixer I c' ≫ fixer I c = fixer I (meet c c') := by
  rw [fixer_eq, fixer_eq, fixer_eq, nerveMap_under_comp, rig_comp]
  congr 3
  refine supp_eq_of fun x => ?_
  simp only [comp_supp, RigidSubset.retr, RigidSubset.incl, meet, interRS, Finset.mem_inter,
    show c.hom.supp = c.tgt.carrier from c.inv, show c'.hom.supp = c'.tgt.carrier from c'.inv]
  tauto

/-- The fixed points of the rigid idempotent of `c`: the image of `N(Under T)`. -/
def fixSub (c : MO S) : (E (ob I S)).Subcomplex where
  obj K := {σ | (fixer I c).app K σ = σ}
  map θ σ hσ := by
    change (fixer I c).app _ ((E (ob I S)).map θ σ) = (E (ob I S)).map θ σ
    rw [NatTrans.naturality_apply, show (fixer I c).app _ σ = σ from hσ]

theorem mem_fixSub_meet (c c' : MO S) {K : SimplexCategoryᵒᵖ} {σ : (E (ob I S)).obj K}
    (h : σ ∈ (fixSub I c).obj K) (h' : σ ∈ (fixSub I c').obj K) : σ ∈ (fixSub I (meet c c')).obj K := by
  change (fixer I (meet c c')).app K σ = σ
  rw [← fixer_meet]
  change (fixer I c).app K ((fixer I c').app K σ) = σ
  rw [show (fixer I c').app K σ = σ from h']
  exact h

theorem ic_mem (c : MO S) {K : SimplexCategoryᵒᵖ} (τ : (E (ob I c.tgt)).obj K) :
    (ic I c).app K τ ∈ (fixSub I c).obj K := by
  change (pc I c ≫ ic I c).app K ((ic I c).app K τ) = (ic I c).app K τ
  have h : ic I c ≫ pc I c ≫ ic I c = ic I c := by rw [← Category.assoc, ic_pc, Category.id_comp]
  exact congrArg (fun t => t.app K τ) h

/-- The restriction along a matching map, as a map of nerves. -/
abbrev im {c c' : MO S} (m : c ⟶ c') : E (ob I c'.tgt) ⟶ E (ob I c.tgt) := nerveMap (Under.map (rigC I m.hom))

theorem pc_of_mem_meet (c c' : MO S) {K : SimplexCategoryᵒᵖ} {σ : (E (ob I S)).obj K}
    (h : σ ∈ (fixSub I (meet c c')).obj K) :
    (pc I c).app K σ = (im I (meetL c c')).app K ((pc I (meet c c')).app K σ) := by
  have hm : ic I (meet c c') ≫ pc I c = im I (meetL c c') := by
    rw [nerveMap_under_comp, rig_comp]
    congr 3
    refine supp_eq_of fun x => ?_
    simp only [comp_supp, RigidSubset.retr, RigidSubset.incl, meet, meetL, interRS, Finset.mem_inter]
    tauto
  conv_lhs => rw [← show (fixer I (meet c c')).app K σ = σ from h]
  exact congrArg (fun t => t.app K ((pc I (meet c c')).app K σ)) hm

theorem pc_of_mem_meet' (c c' : MO S) {K : SimplexCategoryᵒᵖ} {σ : (E (ob I S)).obj K}
    (h : σ ∈ (fixSub I (meet c c')).obj K) :
    (pc I c').app K σ = (im I (meetR c c')).app K ((pc I (meet c c')).app K σ) := by
  have hm : ic I (meet c c') ≫ pc I c' = im I (meetR c c') := by
    rw [nerveMap_under_comp, rig_comp]
    congr 3
    refine supp_eq_of fun x => ?_
    simp only [comp_supp, RigidSubset.retr, RigidSubset.incl, meet, meetR, interRS, Finset.mem_inter]
    tauto
  conv_lhs => rw [← show (fixer I (meet c c')).app K σ = σ from h]
  exact congrArg (fun t => t.app K ((pc I (meet c c')).app K σ)) hm

/-- **The union of the images of the proper retractions.** -/
def uSub (S : RS n) : (E (ob I S)).Subcomplex where
  obj K := {σ | ∃ c : MO S, σ ∈ (fixSub I c).obj K}
  map θ σ := by
    rintro ⟨c, hc⟩
    exact ⟨c, (fixSub I c).map θ hc⟩

/-! ### Gluing over the union -/

section Glue

variable (Y : RigC.{u} ⥤ SSet.{u}) {B : SSet.{u}} (M : ∀ c : MO S, E (ob I c.tgt) ⊗ B ⟶ RN Y)

/-- A simplex of a product. -/
abbrev pr {X X' : SSet.{u}} {K : SimplexCategoryᵒᵖ} (x : X.obj K) (y : X'.obj K) : (X ⊗ X').obj K := (x, y)

/-- The glued value at a simplex of the image of `c`. -/
def gval {K : SimplexCategoryᵒᵖ} (σ : (E (ob I S)).obj K) (c : MO S) (τ : B.obj K) : (RN Y).obj K :=
  (M c).app K (pr ((pc I c).app K σ) τ)

variable {M} (hM : ∀ {c c' : MO S} (m : c ⟶ c'), (im I m ▷ B) ≫ M c = M c')
include hM

theorem gval_indep {K : SimplexCategoryᵒᵖ} (σ : (E (ob I S)).obj K) (c c' : MO S) (hc : σ ∈ (fixSub I c).obj K)
    (hc' : σ ∈ (fixSub I c').obj K) (τ : B.obj K) : gval I Y M σ c τ = gval I Y M σ c' τ := by
  have hm := mem_fixSub_meet I c c' hc hc'
  unfold gval
  rw [pc_of_mem_meet I c c' hm, pc_of_mem_meet' I c c' hm]
  have h1 := congrArg (fun t => t.app K (pr ((pc I (meet c c')).app K σ) τ)) (hM (meetL c c'))
  have h2 := congrArg (fun t => t.app K (pr ((pc I (meet c c')).app K σ) τ)) (hM (meetR c c'))
  exact h1.trans h2.symm

omit hM in
/-- **The glued map on the union.** -/
def glue (hM : ∀ {c c' : MO S} (m : c ⟶ c'), (im I m ▷ B) ≫ M c = M c') : (uSub I S : SSet.{u}) ⊗ B ⟶ RN Y where
  app K := TypeCat.ofHom fun xy => gval I Y M xy.1.1 (Classical.choose xy.1.2) xy.2
  naturality K L θ := by
    ext xy
    change gval I Y M ((E (ob I S)).map θ xy.1.1) _ (B.map θ xy.2) =
      (RN Y).map θ (gval I Y M xy.1.1 (Classical.choose xy.1.2) xy.2)
    have hc := Classical.choose_spec xy.1.2
    have hc' : (E (ob I S)).map θ xy.1.1 ∈ (fixSub I (Classical.choose xy.1.2)).obj L := (fixSub I _).map θ hc
    refine (gval_indep I Y hM ((E (ob I S)).map θ xy.1.1) (Classical.choose ((uSub I S).map θ xy.1.2))
      (Classical.choose xy.1.2) (Classical.choose_spec ((uSub I S).map θ xy.1.2)) hc' (B.map θ xy.2)).trans ?_
    unfold gval
    rw [NatTrans.naturality_apply (pc I (Classical.choose xy.1.2)) θ xy.1.1]
    exact NatTrans.naturality_apply (M (Classical.choose xy.1.2)) θ
      (pr (X := E (ob I (Classical.choose xy.1.2).tgt)) (X' := B) ((pc I _).app K xy.1.1) xy.2)

theorem glue_app (c : MO S) {K : SimplexCategoryᵒᵖ} (σ : (E (ob I S)).obj K) (hσ : σ ∈ (fixSub I c).obj K)
    (τ : B.obj K) : (glue I Y hM).app K (⟨σ, ⟨c, hσ⟩⟩, τ) = gval I Y M σ c τ :=
  gval_indep I Y hM σ _ c (Classical.choose_spec (⟨c, hσ⟩ : ∃ c : MO S, σ ∈ (fixSub I c).obj K)) hσ τ

omit hM in
theorem glue_proj (hM : ∀ {c c' : MO S} (m : c ⟶ c'), (im I m ▷ B) ≫ M c = M c')
    (hMp : ∀ c, M c ≫ proj Y = fst _ _ ≫ ce (ob I c.tgt)) :
    glue I Y hM ≫ proj Y = fst _ _ ≫ (uSub I S).ι ≫ ce (ob I S) := by
  ext K xy
  exact congrArg (fun t => t.app K (pr (X := E (ob I (Classical.choose xy.1.2).tgt)) (X' := B)
    ((pc I (Classical.choose xy.1.2)).app K xy.1.1) xy.2)) (hMp (Classical.choose xy.1.2))

end Glue

/-! ### The matching maps of `MS Y` on `𝓕(𝐧)` are Kan fibrations -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

variable (Y : RigC.{u} ⥤ SSet.{u}) [∀ b, KanComplex (Y.obj b)]

/-- The rigid-subset diagram `S ↦ MS Y (𝐧, I, S)`. -/
abbrev Fd : RS n ⥤ SSet.{u} := PtDiag.rigF n I ⋙ MS Y

theorem elt {X X' : SSet.{u}} {f g : X ⟶ X'} (h : f = g) {K : SimplexCategoryᵒᵖ} (x : X.obj K) :
    f.app K x = g.app K x := by rw [h]

omit [∀ b, KanComplex (Y.obj b)] in
theorem homEquiv_Fd {S T : RS n} (g : S ⟶ T) {K : SSet.{u}} (x : K ⟶ (Fd I Y).obj S) :
    (MapOverL.homEquiv (proj Y) (E (ob I T)) (ce (ob I T)) K (x ≫ (Fd I Y).map g)).1 =
      (nerveMap (Under.map (rigC I g)) ▷ K) ≫ (MapOverL.homEquiv (proj Y) (E (ob I S)) (ce (ob I S)) K x).1 :=
  homEquiv_MSmap Y (rigC I g) x

/-- The matching projection. -/
abbrev mπ (S : RS n) (c : MO S) : matchF (rsReedy n) (Fd I Y) S ⟶ (Fd I Y).obj c.tgt :=
  matchπ (rsReedy n) (restr (rsReedy n) (Fd I Y) ((rsReedy n).deg S)) le_rfl c

omit [∀ b, KanComplex (Y.obj b)] in
theorem mπ_w (S : RS n) {c c' : MO S} (m : c ⟶ c') : mπ I Y S c ≫ (Fd I Y).map m.hom = mπ I Y S c' :=
  limit.w (matchDiag (rsReedy n) le_rfl ⋙ restr (rsReedy n) (Fd I Y) ((rsReedy n).deg S)) m

omit [∀ b, KanComplex (Y.obj b)] in
theorem matchMap_mπ (S : RS n) (c : MO S) : matchMap (rsReedy n) (Fd I Y) S ≫ mπ I Y S c = (Fd I Y).map c.hom :=
  matchMap_matchπ (rsReedy n) (Fd I Y) S c

/-- **The matching maps of `S ↦ Map_{NB}(N(Under (𝐧,I,S)), R_B Y)` lift against horns.** -/
theorem matchMap_rlp (S : RS n) : SSet.modelCategoryQuillen.J.rlp (matchMap (rsReedy n) (Fd I Y) S) := by
  intro A B j hj
  have hres : SSet.modelCategoryQuillen.J.rlp (res (proj Y) (uSub I S).ι (ce (ob I S))) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1
      (MapOverL.res_fibration (proj Y) (proj_leftFibration (Y := Y)) (uSub I S).ι (ce (ob I S)))
  have hl := hres j hj
  constructor
  intro t b sq
  let μ : ∀ c : MO S, B ⟶ (Fd I Y).obj c.tgt := fun c => b ≫ mπ I Y S c
  let M : ∀ c : MO S, E (ob I c.tgt) ⊗ B ⟶ RN Y := fun c =>
    (MapOverL.homEquiv (proj Y) (E (ob I c.tgt)) (ce (ob I c.tgt)) B (μ c)).1
  have hM : ∀ {c c' : MO S} (m : c ⟶ c'), (im I m ▷ B) ≫ M c = M c' := fun {c c'} m => by
    have h := congrArg (fun x => (MapOverL.homEquiv (proj Y) _ (ce (ob I c'.tgt)) B x).1)
      (show μ c ≫ (Fd I Y).map m.hom = μ c' by
        change (b ≫ mπ I Y S c) ≫ _ = _
        rw [Category.assoc, mπ_w])
    exact (homEquiv_Fd I Y m.hom (μ c)).symm.trans h
  have hMp : ∀ c, M c ≫ proj Y = fst _ _ ≫ ce (ob I c.tgt) := fun c =>
    (MapOverL.homEquiv (proj Y) (E (ob I c.tgt)) (ce (ob I c.tgt)) B (μ c)).2
  have hsqc : ∀ c : MO S, t ≫ (Fd I Y).map c.hom = j ≫ μ c := fun c => by
    rw [← matchMap_mπ, ← Category.assoc, sq.w, Category.assoc]
  let bot := (MapOverL.homEquiv (proj Y) (uSub I S : SSet.{u}) ((uSub I S).ι ≫ ce (ob I S)) B).symm
    ⟨glue I Y hM, glue_proj I Y hM hMp⟩
  have hsq : t ≫ res (proj Y) (uSub I S).ι (ce (ob I S)) = j ≫ bot := by
    refine homEquiv_ext Y ?_
    refine (MapOverL.homEquiv_res (proj Y) (uSub I S).ι (ce (ob I S)) t).trans ?_
    refine Eq.trans ?_ (MapOverL.homEquiv_comp (proj Y) _ _ j bot).symm
    rw [Equiv.apply_symm_apply]
    ext K xy
    obtain ⟨⟨σ, ⟨c, hσ⟩⟩, a⟩ := xy
    change (MapOverL.homEquiv (proj Y) _ _ A t).1.app K (pr σ a) = (glue I Y hM).app K (⟨σ, ⟨c, hσ⟩⟩, j.app K a)
    rw [glue_app I Y hM c σ hσ]
    have h := elt ((homEquiv_Fd I Y c.hom t).symm.trans
      ((congrArg (fun x => (MapOverL.homEquiv (proj Y) _ (ce (ob I c.tgt)) A x).1) (hsqc c)).trans
        (MapOverL.homEquiv_comp (proj Y) _ _ j (μ c))))
      (pr (X := E (ob I c.tgt)) (X' := A) ((pc I c).app K σ) a)
    have hfix : (ic I c).app K ((pc I c).app K σ) = σ := hσ
    change (MapOverL.homEquiv (proj Y) _ _ A t).1.app K (pr ((ic I c).app K ((pc I c).app K σ)) a) = _ at h
    rw [hfix] at h
    exact h
  let sq' : CommSq t j (res (proj Y) (uSub I S).ι (ce (ob I S))) bot := CommSq.mk hsq
  obtain ⟨⟨Lf⟩⟩ := @HasLiftingProperty.sq_hasLift _ _ _ _ _ _ j _ hl t bot sq'
  refine ⟨⟨{ l := Lf.l, fac_left := Lf.fac_left, fac_right := ?_ }⟩⟩
  refine limit.hom_ext fun c => ?_
  change Lf.l ≫ matchMap (rsReedy n) (Fd I Y) S ≫ mπ I Y S c = b ≫ mπ I Y S c
  erw [matchMap_mπ]
  change Lf.l ≫ (Fd I Y).map c.hom = μ c
  refine homEquiv_ext Y ((homEquiv_Fd I Y c.hom Lf.l).trans ?_)
  have hL := congrArg (fun x => (MapOverL.homEquiv (proj Y) _ ((uSub I S).ι ≫ ce (ob I S)) B x).1) Lf.fac_right
  simp only [bot, Equiv.apply_symm_apply] at hL
  have hL' := (MapOverL.homEquiv_res (proj Y) (uSub I S).ι (ce (ob I S)) Lf.l).symm.trans hL
  ext K xy
  obtain ⟨τ, β⟩ := xy
  have h := elt hL' (pr (X := (uSub I S : SSet.{u})) (X' := B) ⟨(ic I c).app K τ, ⟨c, ic_mem I c τ⟩⟩ β)
  change (MapOverL.homEquiv (proj Y) _ _ B Lf.l).1.app K (pr ((ic I c).app K τ) β) =
    (glue I Y hM).app K (⟨(ic I c).app K τ, ⟨c, ic_mem I c τ⟩⟩, β) at h
  rw [glue_app I Y hM c _ (ic_mem I c τ)] at h
  refine h.trans ?_
  unfold gval
  have hip : (pc I c).app K ((ic I c).app K τ) = τ := elt (ic_pc I c) τ
  rw [hip]
  rfl

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Match
