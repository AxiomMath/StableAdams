module

public import Mathlib.CategoryTheory.Localization.Construction
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.CutWordProduct
import Batteries.Tactic.Lint.Basic
import Batteries.Tactic.Lint.Misc
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ordinary localization of a free factor

For
`C = Path(M ⊔ E)`, `W = Path(M)` (`Cf M E`, `WM M E`, `Wf M`) and Mathlib's localization
construction, there is a bijection

`C[W⁻¹](x, y) ≃ ∐_{(e_1, …, e_k)} ∏_{i=0}^{k} W[W⁻¹](b_i, a_{i+1})` (`locEquiv`).

The strings of `E` generators separated by arrows of `W[W⁻¹]` form a category
`SC M E` (concatenate strings and compose the two adjacent `W[W⁻¹]` factors at the join); sending
`M` generators to their localized arrows and `E` generators to one-letter strings inverts `W`, so
lifts to `Ψ : C[W⁻¹] ⥤ SC`; evaluation of strings `Ev : SC ⥤ C[W⁻¹]` is inverse to it. The string
`(e_1, …, e_k)` is the list `σ = [e_k, …, e_1]` (listed from the last letter), as for the hammock
formula.
-/

open CategoryTheory Quiver

universe w u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

variable {V : Type u} (M E : V → V → Type w)

/-- `W[W⁻¹]` for `W = Path(M)`, all arrows marked. -/
abbrev LW : Type u := (⊤ : MorphismProperty (Wf M)).Localization

/-- `C[W⁻¹]`. -/
abbrev LC : Type u := (WM M E).Localization

/-- A vertex of `W[W⁻¹]`. -/
abbrev lw (a : V) : LW M := (⊤ : MorphismProperty (Wf M)).Q.obj (a : Wf M)

/-- A vertex of `C[W⁻¹]`. -/
abbrev lc (a : V) : LC M E := (WM M E).Q.obj (vx a)

/-- **The factors** `W[W⁻¹](x, a_1) × W[W⁻¹](b_1, a_2) × ⋯ × W[W⁻¹](b_k, y)` for the letters
`σ = [e_k, …, e_1]` (left nested). -/
def PL (x : V) : List (Ltr E) → V → Type (max u w)
  | [], y => (lw M x ⟶ lw M y)
  | l :: σ, y => PL x σ l.1 × (lw M l.2.1 ⟶ lw M y)

variable {M E}

/-- An `M` generator as an arrow of `W`. -/
abbrev mP {a b : V} (m : M a b) : @Quiver.Hom (Wf M) _ a b :=
  @Quiver.Hom.toPath (MQ M) _ a b m

/-- Postcompose the last factor. -/
def post {x : V} : ∀ {σ : List (Ltr E)} {y z : V}, PL M E x σ y → (lw M y ⟶ lw M z) → PL M E x σ z
  | [], _, _, t, g => (t ≫ g : lw M x ⟶ lw M _)
  | _ :: _, _, _, t, g => (t.1, t.2 ≫ g)

/-- **Concatenation of strings**, composing the two factors at the join. -/
def pcomp {x y : V} {σ : List (Ltr E)} (t : PL M E x σ y) :
    ∀ {τ : List (Ltr E)} {z : V}, PL M E y τ z → PL M E x (τ ++ σ) z
  | [], _, u => post t u
  | _ :: _, _, u => (pcomp t u.1, u.2)

lemma post_id {x : V} : ∀ {σ : List (Ltr E)} {y : V} (t : PL M E x σ y), post t (𝟙 _) = t
  | [], _, t => show (t ≫ 𝟙 _ : lw M x ⟶ _) = t from Category.comp_id _
  | _ :: _, _, t => Prod.ext rfl (Category.comp_id t.2)

lemma post_post {x : V} : ∀ {σ : List (Ltr E)} {y z z' : V} (t : PL M E x σ y) (g : lw M y ⟶ lw M z)
    (g' : lw M z ⟶ lw M z'), post (post t g) g' = post t (g ≫ g')
  | [], _, _, _, t, g, g' => show ((t ≫ g) ≫ g' : lw M x ⟶ _) = t ≫ g ≫ g' from Category.assoc _ _ _
  | _ :: _, _, _, _, t, _, _ => Prod.ext rfl (Category.assoc t.2 _ _)

lemma pcomp_post {x y : V} {σ : List (Ltr E)} (t : PL M E x σ y) :
    ∀ {τ : List (Ltr E)} {z z' : V} (u : PL M E y τ z) (g : lw M z ⟶ lw M z'),
      pcomp t (post u g) = post (pcomp t u) g
  | [], _, _, u, g => (post_post t u g).symm
  | _ :: _, _, _, _, _ => rfl

lemma sig_cons {x z : V} {L₁ L₂ : List (Ltr E)} {l : Ltr E} {X : PL M E x L₁ l.1}
    {Y : PL M E x L₂ l.1} (h : (⟨L₁, X⟩ : Σ σ, PL M E x σ l.1) = ⟨L₂, Y⟩) (f : lw M l.2.1 ⟶ lw M z) :
    (⟨l :: L₁, (Prod.mk X f : PL M E x (l :: L₁) z)⟩ : Σ σ, PL M E x σ z) =
      ⟨l :: L₂, (Prod.mk Y f : PL M E x (l :: L₂) z)⟩ := by
  cases h; rfl

lemma id_pcomp {y : V} : ∀ {τ : List (Ltr E)} {z : V} (u : PL M E y τ z),
    (⟨τ ++ [], pcomp (σ := []) (x := y) (y := y) (𝟙 (lw M y)) u⟩ : Σ σ, PL M E y σ z) = ⟨τ, u⟩
  | [], _, u => Sigma.ext rfl (heq_of_eq (Category.id_comp (Y := lw M _) u))
  | _ :: _, _, u => sig_cons (id_pcomp u.1) u.2

lemma pcomp_assoc {x y z : V} {σ τ : List (Ltr E)} (a : PL M E x σ y) (b : PL M E y τ z) :
    ∀ {ρ : List (Ltr E)} {v : V} (c : PL M E z ρ v),
      (⟨ρ ++ (τ ++ σ), pcomp (pcomp a b) c⟩ : Σ σ, PL M E x σ v) =
        ⟨(ρ ++ τ) ++ σ, pcomp a (pcomp b c)⟩
  | [], _, c => Sigma.ext rfl (heq_of_eq (pcomp_post a b c).symm)
  | _ :: _, _, c => sig_cons (pcomp_assoc a b c.1) c.2

variable (M E) in
/-- The vertex type of the string category. -/
@[nolint unusedArguments]
def SC (_M _E : V → V → Type w) : Type u := V

/-- **The category of strings of `E` generators separated by arrows of `W[W⁻¹]`.** -/
instance : Category (SC M E) where
  Hom x y := Σ σ : List (Ltr E), PL M E (x : V) σ (y : V)
  id x := ⟨[], (𝟙 (lw M (x : V)) : PL M E (x : V) [] (x : V))⟩
  comp f g := ⟨g.1 ++ f.1, pcomp f.2 g.2⟩
  id_comp g := id_pcomp g.2
  comp_id f := Sigma.ext rfl (heq_of_eq (post_id f.2))
  assoc f g h := pcomp_assoc f.2 g.2 h.2

/-- A string. -/
abbrev str {x y : V} (σ : List (Ltr E)) (t : PL M E x σ y) : @Quiver.Hom (SC M E) _ x y := ⟨σ, t⟩

lemma str_comp {x y z : V} {σ τ : List (Ltr E)} (t : PL M E x σ y) (u : PL M E y τ z) :
    str σ t ≫ str τ u = str (τ ++ σ) (pcomp t u) := rfl

/-- The one-letter string of an `E` generator. -/
def single {a b : V} (e : E a b) : PL M E a [⟨a, b, e⟩] b := (𝟙 (lw M a), 𝟙 (lw M b))

/-! ### `W[W⁻¹]` as the empty strings -/

variable (M E) in
/-- **The empty strings** `W[W⁻¹] ⥤ SC`. -/
def J : LW M ⥤ SC M E where
  obj X := (X.as.obj : V)
  map {X Y} g := str (x := (X.as.obj : V)) (y := (Y.as.obj : V)) [] g
  map_id _ := rfl
  map_comp _ _ := rfl

lemma isIso_str_nil {x y : V} (g : lw M x ⟶ lw M y) (hg : IsIso g) :
    IsIso (str (E := E) (x := x) (y := y) [] g) :=
  ⟨⟨str (x := y) (y := x) [] (@CategoryTheory.inv (LW M) _ _ _ g hg),
    Sigma.ext rfl (heq_of_eq (IsIso.hom_inv_id g)), Sigma.ext rfl (heq_of_eq (IsIso.inv_hom_id g))⟩⟩

/-! ### The functor `C ⥤ SC` -/

variable (M E) in
/-- On generators: `M` generators to their localized arrows, `E` generators to one-letter
strings. -/
def phiQ : MEQ M E ⥤q SC M E where
  obj a := (a : V)
  map {a b} x := Sum.elim
    (fun m : M a b => str (x := (a : V)) (y := (b : V)) []
      ((⊤ : MorphismProperty (Wf M)).Q.map (mP m)))
    (fun e : E a b => str (x := (a : V)) (y := (b : V)) [⟨a, b, e⟩]
      (single e))
    (show M a b ⊕ E a b from x)

variable (M E) in
/-- **`C ⥤ SC`.** -/
def Phi : Cf M E ⥤ SC M E := Paths.lift (phiQ M E)

lemma Phi_mA {a b : V} (m : M a b) :
    (Phi M E).map ((mA (M := M) (E := E) (a := a) (b := b) m).toPath) =
      str [] ((⊤ : MorphismProperty (Wf M)).Q.map (mP m)) :=
  Paths.lift_toPath _ _

lemma Phi_eArr {a b : V} (e : E a b) :
    (Phi M E).map (eArr (M := M) e) =
      str [⟨a, b, e⟩] (single e) :=
  Paths.lift_toPath _ _

/-- Functors out of a path category agreeing on objects and, heterogeneously, on generators. -/
theorem pext {Q : Type*} [Quiver Q] {D : Type*} [Category D] {F G : Paths Q ⥤ D}
    (hobj : ∀ a, F.obj a = G.obj a)
    (h : ∀ (a b : Q) (e : a ⟶ b), HEq (F.map e.toPath) (G.map e.toPath)) : F = G :=
  Paths.ext_functor (funext hobj) fun a b e =>
    (conj_eqToHom_iff_heq _ _ (congr_fun (funext hobj) a) (hobj b)).2 (h a b e)

/-- **On `W`, `C ⥤ SC` is `W ⥤ W[W⁻¹] ⥤ SC`.** -/
theorem ιF_Phi : ιF M E ⋙ Phi M E = (⊤ : MorphismProperty (Wf M)).Q ⋙ J M E := by
  refine pext (fun _ => rfl) fun a b m => ?_
  have : (ιF M E).map (mP m) = (mA (M := M) (E := E) (a := a) (b := b) m).toPath :=
    Paths.lift_toPath _ _
  show HEq ((Phi M E).map ((ιF M E).map (mP m)))
    (str (E := E) (x := a) (y := b) [] ((⊤ : MorphismProperty (Wf M)).Q.map (mP m)))
  exact heq_of_eq ((congrArg (Phi M E).map this).trans (Phi_mA m))

lemma Phi_ιF_map {a b : Wf M} (f₀ : a ⟶ b) :
    (Phi M E).map ((ιF M E).map f₀) =
      str (x := (a : V)) (y := (b : V)) [] ((⊤ : MorphismProperty (Wf M)).Q.map f₀) :=
  eq_of_heq (Functor.hcongr_hom (ιF_Phi (M := M) (E := E)) f₀)

lemma Phi_inverts : (WM M E).IsInvertedBy (Phi M E) := by
  intro a b f hf
  obtain ⟨f₀, rfl⟩ := exists_ιF_map (a := (a : V)) (b := (b : V)) f hf
  have : IsIso ((⊤ : MorphismProperty (Wf M)).Q.map f₀) :=
    MorphismProperty.Q_inverts _ _ trivial
  exact cast (congrArg IsIso (Phi_ιF_map (M := M) (E := E) f₀).symm) (isIso_str_nil _ this)

variable (M E) in
/-- **`Ψ : C[W⁻¹] ⥤ SC`**, by the universal property of the localization construction. -/
def Psi : LC M E ⥤ SC M E := Localization.Construction.lift (Phi M E) Phi_inverts

lemma Psi_fac : (WM M E).Q ⋙ Psi M E = Phi M E := Localization.Construction.fac _ _

/-! ### Evaluation of strings -/

variable (M E) in
/-- `W[W⁻¹] ⥤ C[W⁻¹]`, induced by the inclusion. -/
def Lf : LW M ⥤ LC M E :=
  Localization.Construction.lift (ιF M E ⋙ (WM M E).Q) fun _ _ f _ =>
    MorphismProperty.Q_inverts _ _ (ιF_isM f)

lemma Lf_fac : (⊤ : MorphismProperty (Wf M)).Q ⋙ Lf M E = ιF M E ⋙ (WM M E).Q :=
  Localization.Construction.fac _ _

lemma Lf_map_Q {a b : Wf M} (f : a ⟶ b) :
    (Lf M E).map ((⊤ : MorphismProperty (Wf M)).Q.map f) = (WM M E).Q.map ((ιF M E).map f) :=
  eq_of_heq (Functor.hcongr_hom (Lf_fac (M := M) (E := E)) f)

/-- **Evaluate a string** in `C[W⁻¹]`. -/
def evPL {x : V} : ∀ {σ : List (Ltr E)} {y : V}, PL M E x σ y → (lc M E x ⟶ lc M E y)
  | [], _, t => (Lf M E).map t
  | ⟨_, _, e⟩ :: _, _, t => evPL t.1 ≫ (WM M E).Q.map (eArr e) ≫ (Lf M E).map t.2

lemma evPL_post {x : V} : ∀ {σ : List (Ltr E)} {y z : V} (t : PL M E x σ y) (g : lw M y ⟶ lw M z),
    evPL (post t g) = evPL t ≫ (Lf M E).map g
  | [], _, _, t, g => (Lf M E).map_comp t g
  | ⟨_, _, e⟩ :: _, _, _, t, g => by
    change evPL t.1 ≫ _ ≫ (Lf M E).map (t.2 ≫ g) = (evPL t.1 ≫ _ ≫ (Lf M E).map t.2) ≫ _
    rw [Functor.map_comp]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

lemma evPL_pcomp {x y : V} {σ : List (Ltr E)} (t : PL M E x σ y) :
    ∀ {τ : List (Ltr E)} {z : V} (u : PL M E y τ z), evPL (pcomp t u) = evPL t ≫ evPL u
  | [], _, u => evPL_post t u
  | ⟨_, _, e⟩ :: _, _, u => by
    change evPL (pcomp t u.1) ≫ _ ≫ _ = evPL t ≫ evPL u.1 ≫ _ ≫ _
    rw [evPL_pcomp t u.1, Category.assoc]
    rfl

variable (M E) in
/-- **`Ev : SC ⥤ C[W⁻¹]`.** -/
def Ev : SC M E ⥤ LC M E where
  obj x := lc M E (x : V)
  map f := evPL f.2
  map_id x := (Lf M E).map_id (lw M (x : V))
  map_comp f g := evPL_pcomp f.2 g.2

lemma evPL_single {a b : V} (e : E a b) :
    evPL (single e) = (WM M E).Q.map (eArr e) := by
  show evPL (single (M := M) e).1 ≫ (WM M E).Q.map (eArr e) ≫ (Lf M E).map (single (M := M) e).2 = _
  exact (congrArg₂ (· ≫ ·) ((Lf M E).map_id (lw M a))
    ((congrArg ((WM M E).Q.map (eArr e) ≫ ·) ((Lf M E).map_id (lw M b))).trans
      (Category.comp_id _))).trans (Category.id_comp _)

theorem Phi_Ev : Phi M E ⋙ Ev M E = (WM M E).Q := by
  refine pext (fun _ => rfl) fun a b x => heq_of_eq ?_
  rcases hom_cases x with ⟨m, rfl⟩ | ⟨e, rfl⟩
  · exact (congrArg (Ev M E).map (Phi_mA m)).trans
      ((Lf_map_Q _).trans (congrArg (WM M E).Q.map (Paths.lift_toPath _ _)))
  · exact (congrArg (Ev M E).map (Phi_eArr e)).trans (evPL_single e)

/-- **`C[W⁻¹] ⥤ SC ⥤ C[W⁻¹]` is the identity.** -/
theorem Psi_Ev : Psi M E ⋙ Ev M E = 𝟭 (LC M E) := by
  refine Localization.Construction.uniq _ _ ?_
  rw [← Functor.assoc, Psi_fac, Phi_Ev]
  rfl

theorem Lf_Psi : Lf M E ⋙ Psi M E = J M E := by
  refine Localization.Construction.uniq _ _ ?_
  rw [← Functor.assoc, Lf_fac, Functor.assoc, Psi_fac, ιF_Phi]

lemma Psi_Lf_map {a b : V} (g : lw M a ⟶ lw M b) :
    (Psi M E).map ((Lf M E).map g) = str [] g :=
  eq_of_heq (Functor.hcongr_hom (Lf_Psi (M := M) (E := E)) g)

lemma Psi_Q_eArr {a b : V} (e : E a b) :
    (Psi M E).map ((WM M E).Q.map (eArr e)) =
      str [⟨a, b, e⟩] (single e) :=
  (eq_of_heq (Functor.hcongr_hom (Psi_fac (M := M) (E := E)) (eArr e))).trans (Phi_eArr e)

/-- **`SC ⥤ C[W⁻¹] ⥤ SC` is the identity on strings.** -/
theorem Psi_evPL {x : V} : ∀ {σ : List (Ltr E)} {y : V} (t : PL M E x σ y),
    (Psi M E).map (evPL t) = str σ t
  | [], _, t => Psi_Lf_map t
  | ⟨a, b, e⟩ :: σ, _, t => by
    refine ((Psi M E).map_comp (evPL t.1) ((WM M E).Q.map (eArr e) ≫ (Lf M E).map t.2)).trans ?_
    refine (congrArg ((Psi M E).map (evPL t.1) ≫ ·) ((Psi M E).map_comp _ _)).trans ?_
    refine (congrArg₂ (· ≫ ·) (Psi_evPL t.1)
      (congrArg₂ (· ≫ ·) (Psi_Q_eArr e) (Psi_Lf_map t.2))).trans ?_
    exact congrArg (str (⟨a, b, e⟩ :: σ)) (Prod.ext (post_id t.1) (Category.id_comp t.2))

/-- **The ordinary formula**:
`C[W⁻¹](x, y) ≃ ∐_{(e_1, …, e_k)} ∏_{i=0}^{k} W[W⁻¹](b_i, a_{i+1})`, the string `(e_1, …, e_k)`
being `σ.reverse`. The inverse evaluates a string (`locEquiv_symm_apply`). -/
def locEquiv (x y : V) : (lc M E x ⟶ lc M E y) ≃ Σ σ : List (Ltr E), PL M E x σ.reverse y where
  toFun f := ⟨((Psi M E).map f).1.reverse,
    (List.reverse_reverse ((Psi M E).map f).1).symm ▸ ((Psi M E).map f).2⟩
  invFun g := evPL g.2
  left_inv f := by
    have key : ∀ (s : Σ σ : List (Ltr E), PL M E x σ y),
        evPL ((List.reverse_reverse s.1).symm ▸ s.2 : PL M E x s.1.reverse.reverse y) = evPL s.2 := by
      rintro ⟨σ, t⟩
      have h : ∀ (τ : List (Ltr E)) (hτ : σ = τ), evPL (hτ ▸ t : PL M E x τ y) = evPL t := by
        rintro τ rfl; rfl
      exact h _ _
    refine (key _).trans ?_
    exact eq_of_heq (Functor.hcongr_hom (Psi_Ev (M := M) (E := E)) f)
  right_inv g := by
    obtain ⟨σ, t⟩ := g
    have h : (Psi M E).map (evPL t) = str σ.reverse t := Psi_evPL t
    have key : ∀ (s : @Quiver.Hom (SC M E) _ x y), s = str σ.reverse t →
        (⟨s.1.reverse, (List.reverse_reverse s.1).symm ▸ s.2⟩ :
          Σ σ : List (Ltr E), PL M E x σ.reverse y) = ⟨σ, t⟩ := by
      rintro s rfl
      have h2 : ∀ (τ : List (Ltr E)) (hτ : σ.reverse = τ),
          HEq (hτ ▸ t : PL M E x τ y) t := by
        rintro τ rfl; rfl
      exact Sigma.ext (List.reverse_reverse σ) (h2 _ _)
    exact key _ h

lemma locEquiv_symm_apply (x y : V) (g : Σ σ : List (Ltr E), PL M E x σ.reverse y) :
    (locEquiv x y).symm g = evPL g.2 := rfl

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

end
