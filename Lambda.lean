-- Basic definitions

inductive Ty where
| unit: Ty
| arrow: Ty → Ty → Ty

inductive Term where
| fvar (v: Nat): Term
| bvar (v: Nat): Term
| app (f: Term)(t: Term): Term
| lam (ty: Ty)(t: Term): Term
| unit: Term

def Term.openAt (fv: Nat)(lvl: Nat): Term → Term
| .fvar v => .fvar v
| .bvar v => if v = lvl then .fvar fv else .bvar v
| .app f t => .app (f.openAt fv lvl) (t.openAt fv lvl)
| .lam ty t => .lam ty (t.openAt fv lvl.succ)
| .unit => .unit

def Term.open (t: Term)(fv: Nat): Term := .openAt fv 0 t

def Term.closeAt (fv: Nat)(lvl: Nat): Term → Term
| .fvar v => if v = fv then .bvar lvl else .fvar v
| .bvar v => .bvar v
| .app f t => .app (f.closeAt fv lvl) (t.closeAt fv lvl)
| .lam ty t => .lam ty (t.closeAt fv lvl.succ)
| .unit => .unit

def Term.close (t: Term)(fv: Nat): Term := .closeAt fv 0 t

def Term.fSubst (fv: Nat)(new: Term): Term → Term
| .fvar v => if v = fv then new else .fvar v
| .bvar v => .bvar v
| .app f t => .app (Term.fSubst fv new f) (Term.fSubst fv new t)
| .lam ty t => .lam ty (Term.fSubst fv new t)
| .unit => .unit

def Term.substAt (lvl: Nat)(new: Term): Term → Term
| .fvar v => .fvar v
| .unit => .unit
| .bvar l => if l = lvl then new else .bvar l
| .app f v => .app (Term.substAt lvl new f) (Term.substAt lvl new v)
| .lam ty t => .lam ty (Term.substAt lvl.succ new t)

def Term.subst (e: Term)(new: Term): Term := Term.substAt 0 new e

def Term.minCtx: Term → Nat
| .fvar n => n.succ
| .bvar _ => 0
| .unit => 0
| .app f t => max (Term.minCtx f) (Term.minCtx t)
| .lam _ l => Term.minCtx l

theorem lt_of_minCtx {n: Nat}(h: (Term.fvar v).minCtx ≤ n): v < n := by
  simp [Term.minCtx] at h
  exact Nat.le_of_succ_le_succ (Nat.lt_succ_of_le h)

theorem minCtx_app_left {f t: Term}{n: Nat}(h: (f.app t).minCtx ≤ n): f.minCtx ≤ n := by
  dsimp [Term.minCtx] at h
  exact (Nat.max_le.mp h).left

theorem minCtx_app_right {f t: Term}{n: Nat}(h: (f.app t).minCtx ≤ n): t.minCtx ≤ n := by
  dsimp [Term.minCtx] at h
  exact (Nat.max_le.mp h).right

def Term.maxEsc: Term → Nat
| .fvar _ => 0
| .bvar n => n.succ
| .unit => 0
| .app f t => max (Term.maxEsc f) (Term.maxEsc t)
| .lam _ l => (Term.maxEsc l).pred

-- Small step

inductive Step: Term → Term → Prop where
| appL {f f'} v (h: Step f f') : Step (.app f v) (.app f' v)
| appR f {v v'} (h: Step v v') : Step (.app f v) (.app f v')
| lam α {e e'} (eq: e.minCtx = e'.minCtx) (h: ∀l, e.minCtx ≤ l → Step (e.open l) (e'.open l))
  : Step (.lam α e) (.lam α e')
| redex α e v : Step (.app (.lam α e) v) (e.subst v)

notation e " ⇀ " e' => Step e e'

-- Typed context
-- Note the opposite order of asumptions (assumptions are added to the start of the list)

def Ctx := List Ty

def Ctx.getTy (ctx: Ctx)(n: Nat)(h: n < List.length ctx): Ty :=
  let lst: List Ty := ctx
  lst[lst.length - 1 - n]'(by grind)

def Ctx.getTy_head α Γ: Ctx.getTy (α::Γ) Γ.length Nat.le.refl = α := by simp [Ctx.getTy]

def Ctx.getTy_cons
    (le: n < Γ.length) (h: Ctx.getTy Γ n le = α)(β: Ty)
  : Ctx.getTy (β::Γ) n (Nat.lt_succ_of_lt le) = α := by
  have a : List.length Γ - n ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr le
  have b : List.length Γ - n - 1 = List.length Γ - 1 - n := by
    exact Nat.sub_right_comm (List.length Γ) n 1
  simp [Ctx.getTy, List.getElem_cons, a, b] at ⊢ h
  exact h

inductive Wty: Ctx → Term → Ty → Prop where
| unit Γ                                : Wty Γ .unit .unit
| start Γ α                             : Wty (α :: Γ) (.fvar Γ.length) α
| weak {Γ α v} β (h: Wty Γ (.fvar v) α) : Wty (β :: Γ) (.fvar v) α
| app {Γ α β} f e
    (hf: Wty Γ f (.arrow α β)) (he: Wty Γ e α)
  : Wty Γ (.app f e) β
| lam {Γ α β} e e'
    (eq: e' = e.close Γ.length)
    (h: Wty (α :: Γ) e β)
  : Wty Γ (.lam α e') (.arrow α β)

notation ctx " ⊢ " term " : " ty => Wty ctx term ty

-- Basic lemmas

theorem closeAt_maxEsc_le (e: Term)(n: Nat)(esc: Nat)(eh: e.maxEsc ≤ esc.succ)
  : (Term.closeAt n esc e).maxEsc ≤ esc.succ := by
  induction e generalizing esc with
  | fvar v =>
    grind only [Term.closeAt, Term.maxEsc, cases Or]
  | bvar v => exact eh
  | unit => exact eh
  | app f t hf ht =>
    grind only [Term.closeAt, Term.maxEsc, = Nat.max_def, cases Or]
  | lam α t ih =>
    show (Term.closeAt n (esc + 1) t).maxEsc - 1 ≤ esc + 1
    have eh : t.maxEsc - 1 ≤ esc + 1 :=  eh
    grind only [cases Or]

theorem close_maxEsc_le_one (e: Term)(n: Nat)(h: e.maxEsc = 0): (e.close n).maxEsc ≤ 1 :=
  closeAt_maxEsc_le e n 0 (h ▸ Nat.zero_le (Nat.succ 0))

theorem no_escape {Γ α e}(ht: Γ ⊢ e : α): e.maxEsc = 0 := by
  induction ht with
  | unit Γ => rfl
  | start Γ α => rfl
  | @weak Γ α e β h ih => exact ih
  | @app Γ α β f e hf he ihf ihe =>
    simp [Term.maxEsc, ihf, ihe]
  | @lam Γ α β e e' eq h ih =>
    exact eq ▸ Nat.sub_eq_zero_of_le (close_maxEsc_le_one e Γ.length ih)

theorem closeAt_minCtx (e: Term)(n: Nat)(lvl: Nat)(h: e.minCtx ≤ n.succ)
  : (Term.closeAt n lvl e).minCtx ≤ n := by
  induction e generalizing lvl with
  | fvar v =>
    show (if v = n then Term.bvar lvl else Term.fvar v).minCtx ≤ n
    if vn: v = n then
      simp only [vn, ↓reduceIte, Term.minCtx, Nat.zero_le]
    else
      grind only [Term.minCtx]
  | bvar => exact Nat.zero_le n
  | unit => exact Nat.zero_le n
  | app f t hf ht =>
    grind only [Term.closeAt, Term.minCtx, = Nat.max_def, cases Or]
  | lam α t ih =>
    exact ih lvl.succ h

theorem close_minCtx (e: Term)(n: Nat)(h: e.minCtx ≤ n.succ): (e.close n).minCtx ≤ n :=
  closeAt_minCtx e n 0 h

theorem minCtx_le_typed {Γ α e}(ht: Γ ⊢ e : α): e.minCtx ≤ Γ.length := by
  induction ht with
  | unit Γ => simp only [Term.minCtx, Nat.zero_le]
  | start Γ α => exact Nat.le_refl (Γ.length + 1)
  | @weak Γ α e β h ih => exact Nat.le_add_right_of_le ih
  | @app Γ α β f e hf he ihf ihe =>
    exact Nat.max_le_of_le_of_le ihf ihe
  | @lam Γ α β e e' eq h ih =>
    exact eq ▸ close_minCtx e Γ.length ih

theorem fvar_lt_ctx (h: Γ ⊢ .fvar v : α): v < Γ.length :=
  match h with
  | .start Γ β => Nat.lt_add_one Γ.length
  | .weak β h => Nat.lt_succ_of_lt (fvar_lt_ctx h)

theorem var_ty_eq_getTy (h: Γ ⊢ .fvar v : α): α = Γ.getTy v (fvar_lt_ctx h) := by
  induction Γ generalizing α with
  | nil => exact absurd (fvar_lt_ctx h) (of_decide_eq_false rfl)
  | cons β Γ ih =>
    cases h with
    | start =>
      exact (Ctx.getTy_head β Γ).symm
    | weak _ h =>
      have : v < Γ.length := minCtx_le_typed h
      exact Eq.symm (Ctx.getTy_cons this (ih h).symm _)

theorem eq_of_wty_head (h: (β :: Γ) ⊢ Term.fvar Γ.length : α): α = β :=
  Ctx.getTy_head β Γ ▸ var_ty_eq_getTy h

theorem eq_of_wty_eq (h₁: Γ ⊢ Term.fvar n : α)(h₂: Γ ⊢ Term.fvar n : β)
  : α = β :=
  (var_ty_eq_getTy h₁).trans (var_ty_eq_getTy h₂).symm

theorem close_open_eq_self_aux (e: Term)(lvl: Nat)(esc: e.maxEsc ≤ lvl)
    (n: Nat)(h: e.minCtx ≤ n.succ)
  : (Term.openAt n lvl (Term.closeAt n lvl e)) = e := by
  induction e generalizing lvl with
  | unit => rfl
  | fvar v => grind only [Term.closeAt, Term.openAt, cases Or]
  | bvar v => grind only [Term.closeAt, Term.openAt, Term.maxEsc, cases Or]
  | app f t hf ht =>
    grind only [Term.closeAt, Term.openAt, Term.maxEsc, Term.minCtx, = Nat.max_def, cases Or]
  | lam α t ih =>
    have esc: t.maxEsc - 1 ≤ lvl := esc
    grind only [Term.closeAt, Term.minCtx, Term.openAt, cases Or]

theorem close_open_eq_self (i: Term)(esc: i.maxEsc = 0)(n: Nat)(h: i.minCtx ≤ n.succ)
  : (i.close n).open n = i :=
  close_open_eq_self_aux i 0 (Nat.le_zero.mpr esc) n h

theorem open_close_eq_self_aux (i: Term)(n: Nat)(h: i.minCtx ≤ n)(lvl: Nat)
  : Term.closeAt n lvl (Term.openAt n lvl i) = i := by
  induction i generalizing lvl with
  | unit => rfl
  | fvar v =>
    grind only [Term.openAt, Term.closeAt, Term.minCtx, cases Or]
  | bvar v =>
    grind only [Term.closeAt, Term.openAt, cases Or]
  | app f t hf ht =>
    simp [Term.closeAt, Term.openAt, hf (minCtx_app_left h), ht (minCtx_app_right h)]
  | lam α t ih =>
    exact congrArg (Term.lam α) (ih h (lvl + 1))

theorem open_close_eq_self (i: Term)(n: Nat)(h: i.minCtx ≤ n)
  : (i.open n).close n = i :=
  open_close_eq_self_aux i n h 0

theorem closeAt_eq_self (lvl: Nat)(h: v.minCtx ≤ c): v = Term.closeAt c lvl v := by
  induction v generalizing lvl with
  | fvar u =>
    have : u ≠ c := Nat.ne_of_lt h
    simp [Term.closeAt, this]
  | bvar u => rfl
  | unit => rfl
  | app f t hf ht =>
    have := Nat.max_le.mp h
    rw [Term.closeAt, ←hf _ (minCtx_app_left h), ←ht _ (minCtx_app_right h)]
  | lam α t ih =>
    rw [Term.closeAt, ←ih (lvl + 1) h]

theorem substAt_eq_openAt_fsubst (f v: Term)(n: Nat)(hn: f.minCtx ≤ n)(lvl: Nat)
  : (Term.substAt lvl v f) = (.fSubst n v (.openAt n lvl f)) := by
  induction f generalizing lvl with
  | unit => rfl
  | fvar var =>
    show Term.fvar var = if var = n then v else Term.fvar var
    grind only [Term.minCtx, cases Or]
  | bvar u =>
    dsimp [Term.substAt, Term.fSubst, Term.openAt]
    grind only [Term.minCtx, Term.fSubst, cases Or]
  | app e₁ e₂ ih₁ ih₂ =>
    dsimp [Term.substAt, Term.fSubst, Term.openAt]
    simp [ih₁ (minCtx_app_left hn), ih₂ (minCtx_app_right hn)]
  | lam α t ih =>
    dsimp [Term.substAt, Term.fSubst, Term.openAt]
    simp [ih hn lvl.succ]

theorem subst_eq_open_fsubst (f v: Term)(n: Nat)(hn: f.minCtx ≤ n)
  : f.subst v = .fSubst n v (f.open n) :=
  substAt_eq_openAt_fsubst f v n hn 0

-- Definitions and lemmas for weakening

def Term.fShiftUp (n: Nat): Term → Term
| .unit => unit
| .bvar v => .bvar v
| .fvar v => if v < n then .fvar v else .fvar v.succ
| .app f t => .app (.fShiftUp n f) (.fShiftUp n t)
| .lam α t => .lam α (.fShiftUp n t)

theorem fShiftUp_eq_self (e: Term)(h: e.minCtx ≤ n): e.fShiftUp n = e := by
  induction e <;> grind only [Term.fShiftUp, = Nat.max_def, Term.minCtx, cases Or]

theorem fShiftUp_close_comm_aux {n n₁ n₂}(hn: n = n₁ + n₂)(hc: e.minCtx ≤ n.succ)(lvl: Nat)
  : Term.fShiftUp n₂ (Term.closeAt n lvl e) =
    Term.closeAt (n₁ + n₂ + 1) lvl (Term.fShiftUp n₂ e) := by
  induction e generalizing lvl with
  | unit => rfl
  | fvar v =>
    grind only [Term.fShiftUp, Term.closeAt, cases Or]
  | bvar v => rfl
  | app f t hf ht =>
    dsimp [Term.fShiftUp, Term.closeAt]
    simp [hf (minCtx_app_left hc), ht (minCtx_app_right hc)]
  | lam α t ih =>
    dsimp [Term.minCtx] at hc
    dsimp [Term.fShiftUp, Term.closeAt]
    simp [ih hc]

theorem fShiftUp_close_comm {n n₁ n₂}(hn: n = n₁ + n₂)(hc: e.minCtx ≤ n.succ)
  : Term.fShiftUp n₂ (e.close n) = (Term.fShiftUp n₂ e).close (n₁ + n₂ + 1) :=
  fShiftUp_close_comm_aux hn hc 0

theorem Wty.gen_weak {Γ₁ Γ₂: List Ty}
    (β: Ty)(hg: Γ = Γ₁ ++ Γ₂)(h: Γ ⊢ e: α): (Γ₁ ++ β::Γ₂) ⊢ e.fShiftUp Γ₂.length: α := by
  induction h generalizing Γ₁ Γ₂ with
  | unit Γ =>
    exact unit _
  | start Γ α =>
    show (Γ₁ ++ β :: Γ₂) ⊢
      if Γ.length < Γ₂.length
      then Term.fvar Γ.length
      else Term.fvar (Γ.length + 1) : α
    match Γ₁, Γ₂ with
    | [], [] => exact absurd hg (by simp)
    | δ::Γ₁, [] =>
      show (δ :: (Γ₁ ++ [β])) ⊢ Term.fvar (Γ.length + 1) : α
      have hg : α = δ ∧ Γ = Γ₁ := by simp at hg; exact hg
      have : (Γ ++ [β]).length = Γ.length + 1 := by simp
      suffices h: (α :: (Γ ++ [β])) ⊢ Term.fvar (Γ ++ [β]).length : α by
        rwa [←hg.1, ←hg.2, ←this]
      exact start (Γ ++ [β]) α
    | [], η::Γ₂ =>
      have hg : α = η ∧ Γ = Γ₂ := by simp at hg; exact hg
      suffices h: (β :: η :: Γ₂) ⊢ Term.fvar Γ₂.length : η by simpa [hg]
      exact weak β (start Γ₂ η)
    | δ::Γ₁, η::Γ₂ =>
      grind only [= List.length_append, !start, = List.cons_append, = List.length_cons, cases Or]
  | @weak Γ α v γ h ih =>
    show (Γ₁ ++ β :: Γ₂) ⊢ Term.fShiftUp Γ₂.length (Term.fvar v) : α
    match Γ₁, Γ₂ with
    | [], [] => exact absurd hg (by simp)
    | [], .cons δ₂ Γ₂ =>
      have : v < Γ.length + 1 := Nat.lt_add_right 1 (minCtx_le_typed h)
      have hg: γ = δ₂ ∧ Γ = Γ₂ := by simp at hg; exact hg
      suffices h: (β :: δ₂ :: Γ) ⊢ Term.fvar v : α by
        simpa [Term.fShiftUp, ←hg.2, this]
      exact weak β (weak δ₂ h)
    | .cons δ₁ Γ₁, Γ₂ =>
      grind [Term.fShiftUp, Wty.weak]
  | @app Γ α γ f e hf he ihf ihe =>
    exact app _ _ (ihf hg) (ihe hg)
  | @lam Γ α γ e e' eq h ih =>
    show (Γ₁ ++ β :: Γ₂) ⊢ Term.lam α (Term.fShiftUp Γ₂.length e') : α.arrow γ
    refine lam (Term.fShiftUp Γ₂.length e) _ ?_ ?_
    · show Term.fShiftUp Γ₂.length e' = (Term.fShiftUp Γ₂.length e).close (Γ₁ ++ β :: Γ₂).length
      have : (Γ₁ ++ β :: Γ₂).length = (Γ₁.length + Γ₂.length + 1) := by
        rw [List.length_append, List.length_cons, Nat.add_assoc]
      exact eq ▸ this ▸ fShiftUp_close_comm (hg ▸ List.length_append) (minCtx_le_typed h)
    · show (α :: (Γ₁ ++ β :: Γ₂)) ⊢ Term.fShiftUp Γ₂.length e : γ
      have : α :: Γ = (α :: Γ₁) ++ Γ₂ := hg ▸ rfl
      exact ih this

theorem Wty.cons_weak {Γ: List Ty}(β: Ty)(h: Γ ⊢ e: α): (β::Γ) ⊢ e: α :=
  have e: Term.fShiftUp Γ.length e = e := fShiftUp_eq_self e (minCtx_le_typed h)
  have : Γ = [] ++ Γ := rfl
  e ▸ Wty.gen_weak β this h

theorem Wty.append_weak {Γ Δ: List Ty}(h: Γ ⊢ e: α): (Δ ++ Γ) ⊢ e: α :=
  match Δ with
  | [] => h
  | δ :: _ => cons_weak δ (Wty.append_weak h)

-- Definitions and lemmas for strengthening

theorem var_strn (h: (δ :: Γ) ⊢ Term.fvar n : α)(le: n < Γ.length): Γ ⊢ Term.fvar n : α :=
  match h with
  | .start _ _ => absurd le (Nat.lt_irrefl Γ.length)
  | .weak _ h => h

def Term.occurs (v: Nat): Term → Prop
| .unit => False
| .bvar _ => False
| .fvar u => v = u
| .app f t => occurs v f ∨ occurs v t
| .lam _ t => occurs v t

theorem occurs_close_of_occurs_aux (h: Term.occurs k e)(hk: k < n)(lvl: Nat)
  : Term.occurs k (Term.closeAt n lvl e) := by
  induction e generalizing lvl with
  | unit => simp [Term.occurs] at h
  | fvar v =>
    show Term.occurs k (if v = n then Term.bvar lvl else Term.fvar v)
    have h: k = v := h
    grind only [Term.occurs, cases Or]
  | bvar v => simp [Term.occurs] at h
  | app f t hf ht =>
    exact h.elim (λh => .inl (hf h lvl)) (λh => .inr (ht h lvl))
  | lam α t ih => exact ih h (lvl + 1)

theorem occurs_close_of_occurs (h: Term.occurs k e)(hk: k < n): Term.occurs k (e.close n) :=
  occurs_close_of_occurs_aux h hk 0

theorem le_minCtx_of_not_occurs (h: e.minCtx ≤ n.succ)(no: ¬Term.occurs n e): e.minCtx ≤ n := by
  induction e  with
  | unit => exact Nat.zero_le n
  | fvar v =>
    show v + 1 ≤ n
    have : v + 1 ≤ n.succ:= lt_of_minCtx h
    have no: ¬n = v := no
    grind only
  | bvar v => exact Nat.zero_le n
  | app f t hf ht =>
    show max f.minCtx t.minCtx ≤ n
    have no: ¬Term.occurs n f ∧ ¬Term.occurs n t :=
      by simp [Term.occurs] at no; exact no
    exact Nat.max_le_of_le_of_le (hf (minCtx_app_left h) no.1) (ht (minCtx_app_right h) no.2)
  | lam α t ih => exact ih h no

theorem not_occurs_fSubst (hv: ¬Term.occurs k v): ¬Term.occurs k (Term.fSubst k v e) := by
  induction e with
  | unit => exact False.elim
  | bvar => exact False.elim
  | fvar u =>
    show ¬Term.occurs k (if u = k then v else Term.fvar u)
    grind [Term.occurs]
  | app f t hf ht => exact not_or_intro hf ht
  | lam _ t ih => exact ih

theorem not_occurs_of_minCtx (h: e.minCtx ≤ n): ¬Term.occurs n e := by
  induction e with
  | unit => exact False.elim
  | bvar => exact False.elim
  | fvar u => exact Nat.ne_of_lt' h
  | app f t hf ht =>
    exact not_or_intro (hf (minCtx_app_left h)) (ht (minCtx_app_right h))
  | lam _ t ih => exact ih h

def Term.fShiftDown (n: Nat): Term → Term
| .unit => unit
| .bvar v => .bvar v
| .fvar v => if v ≤ n then .fvar v else .fvar v.pred
| .app f t => .app (.fShiftDown n f) (.fShiftDown n t)
| .lam α t => .lam α (.fShiftDown n t)

theorem fShiftDown_close_comm_aux {n n₁ n₂: Nat}
    (hn: n = n₁ + n₂ + 1)(hc: e.minCtx ≤ n.succ)
    (oc: ¬Term.occurs n₂ e)(lvl: Nat)
  : Term.fShiftDown n₂ (Term.closeAt n lvl e) =
    Term.closeAt (n₁ + n₂) lvl (Term.fShiftDown n₂ e):= by
  induction e generalizing lvl with
  | unit => rfl
  | fvar v =>
    show Term.fShiftDown n₂ (if v = n then Term.bvar lvl else Term.fvar v) =
      Term.closeAt (n₁ + n₂) lvl (if v ≤ n₂ then Term.fvar v else Term.fvar (v - 1))
    if vn₂: v ≤ n₂ then
      have : v ≠ n := by grind only
      suffices h: ¬v = n₁ + n₂ by simpa [vn₂, this, Term.fShiftDown, Term.closeAt]
      have oc: ¬n₂ = v := oc
      grind only
    else if vn: v = n then
      have : ¬n ≤ n₂ := by grind only
      suffices h: n - 1 = n₁ + n₂ by simpa [vn, this, Term.fShiftDown, Term.closeAt]
      grind only
    else
      suffices h: ¬v - 1 = n₁ + n₂ by simpa [vn₂, vn, Term.fShiftDown, Term.closeAt]
      have hc: v + 1 ≤ n + 1 := hc
      grind only
  | bvar v => rfl
  | app f t hf ht =>
    have oc: ¬Term.occurs n₂ f ∧ ¬Term.occurs n₂ t := by simp [Term.occurs] at oc; exact oc
    have l := hf (minCtx_app_left hc) oc.1 lvl
    have r := ht (minCtx_app_right hc) oc.2 lvl
    simp [Term.fShiftDown, Term.closeAt, l, r]
  | lam α t ih =>
    exact congrArg (Term.lam α) (ih hc oc (lvl + 1))

theorem fShiftDown_close_comm {n n₁ n₂: Nat}
    (hn: n = n₁ + n₂ + 1)(hc: e.minCtx ≤ n.succ)(oc: ¬Term.occurs n₂ e)
  : Term.fShiftDown n₂ (e.close n) = (Term.fShiftDown n₂ e).close (n₁ + n₂) :=
  fShiftDown_close_comm_aux hn hc oc 0

theorem fShiftDown_eq_self (h: e.minCtx ≤ n): Term.fShiftDown n e = e := by
  induction e with
  | unit => rfl
  | fvar v =>
    show (if v ≤ n then Term.fvar v else Term.fvar (v - 1)) = Term.fvar v
    have : v ≤ n := Nat.le_of_succ_le (lt_of_minCtx h)
    simp [this]
  | bvar v => rfl
  | app f t hf ht =>
    suffices h: Term.fShiftDown n f = f ∧ Term.fShiftDown n t = t by
      simpa [Term.fShiftDown]
    exact ⟨hf (minCtx_app_left h), ht (minCtx_app_right h)⟩
  | lam α t ih => exact congrArg _ (ih h)

theorem gen_strn {Γ₁ Γ₂: List Ty}
    (β: Ty)(hg: Γ = Γ₁ ++ β :: Γ₂)
    (no: ¬Term.occurs Γ₂.length e)
    (h: Γ ⊢ e : α)
  : (Γ₁ ++ Γ₂) ⊢ Term.fShiftDown Γ₂.length e : α := by
  induction h generalizing Γ₁ Γ₂ with
  | unit => exact Wty.unit (Γ₁ ++ Γ₂)
  | start Γ α =>
    show (Γ₁ ++ Γ₂) ⊢
      if Γ.length ≤ Γ₂.length then Term.fvar Γ.length else Term.fvar (Γ.length - 1) : α
    match Γ₁, Γ₂ with
    | [], Δ₂ =>
      have hg: α = β ∧ Γ = Δ₂ := by simp at hg; exact hg
      have no: ¬Δ₂.length = Γ.length := no
      simp [hg] at no
    | δ₁::Δ₁, Δ₂ =>
      grind [Wty.start]
  | @weak Γ α v γ h ih =>
    show (Γ₁ ++ Γ₂) ⊢ Term.fShiftDown Γ₂.length (Term.fvar v) : α
    match Γ₁, Γ₂ with
    | [], Γ₂ =>
      have hg: γ = β ∧ Γ = Γ₂ := by simp at hg; exact hg
      have : v ≤ Γ₂.length := Nat.le_of_succ_le (hg.2 ▸ fvar_lt_ctx h)
      simp [Term.fShiftDown, this, hg.2 ▸ h]
    | δ₁::Γ₁, Γ₂ =>
      have hg: γ = δ₁ ∧ Γ = Γ₁ ++ β :: Γ₂ := by simp at hg; exact hg
      exact Wty.cons_weak δ₁ (ih hg.2 no)
  | @app Γ α γ f e hf he ihf ihe =>
    have no : ¬Term.occurs Γ₂.length f ∧ ¬Term.occurs Γ₂.length e := not_or.mp no
    exact Wty.app _ _ (ihf hg no.1) (ihe hg no.2)
  | @lam Γ α γ e e' eq h ih =>
    show (Γ₁ ++ Γ₂) ⊢ Term.lam α (Term.fShiftDown Γ₂.length e') : α.arrow γ
    have no : ¬Term.occurs Γ₂.length (e.close (Γ₁.length + (Γ₂.length + 1))) :=
      by simp [eq, Term.occurs, hg] at no; exact no
    have no: ¬Term.occurs Γ₂.length e :=
      no ∘ (λq => occurs_close_of_occurs q (by grind))
    refine Wty.lam (Term.fShiftDown Γ₂.length e) _ ?_ ?_
    · suffices h: Term.fShiftDown Γ₂.length (e.close (Γ₁.length + (Γ₂.length + 1))) =
          (Term.fShiftDown Γ₂.length e).close (Γ₁.length + Γ₂.length) by
        simpa [eq, hg]
      have : e.minCtx ≤ (α :: (Γ₁ ++ β :: Γ₂)).length := hg ▸ minCtx_le_typed h
      have : e.minCtx ≤ (Γ₁.length + (Γ₂.length + 1)).succ := by grind
      exact fShiftDown_close_comm rfl this no
    · show (α :: (Γ₁ ++ Γ₂)) ⊢ Term.fShiftDown Γ₂.length e : γ
      exact @ih (α::Γ₁) Γ₂ (congrArg (α::·) hg) no

theorem cons_strn {Δ: List Ty}
    (β: Ty)(hg: Γ = β :: Δ)
    (no: ¬Term.occurs Δ.length e)
    (h: Γ ⊢ e : α)
  : Δ ⊢ e : α := by
  have : Γ = [] ++ β :: Δ := hg
  have : Δ ⊢ Term.fShiftDown Δ.length e : α := gen_strn _ this no h
  have ctx: e.minCtx ≤ (β :: Δ).length := hg ▸ minCtx_le_typed h
  have ctx: e.minCtx ≤ Δ.length := le_minCtx_of_not_occurs ctx no
  exact fShiftDown_eq_self ctx ▸ this

-- Substitution lemmas

theorem fSubst_close_comm_aux (lvl: Nat)(hn: n < c)(hc: e.minCtx ≤ c.succ)(hv: v.minCtx ≤ c)
  : Term.fSubst n v (.closeAt c lvl e) = .closeAt c lvl (Term.fSubst n v e) := by
  induction e generalizing lvl with
  | fvar u =>
    show Term.fSubst n v (if u = c then Term.bvar lvl else Term.fvar u) =
      Term.closeAt c lvl (if u = n then v else Term.fvar u)
    if uc: u = c then
      have : c ≠ n := Ne.symm (Nat.ne_of_lt hn)
      simp [uc, this, Term.fSubst, Term.closeAt]
    else
      simp [uc, Term.fSubst]
      if un: u = n then
        simp [un]
        exact closeAt_eq_self lvl hv
      else
        simpa [un, Term.closeAt]
  | bvar u => simp [Term.fSubst, Term.closeAt]
  | unit => rfl
  | app f t hf ht =>
    simp [Term.fSubst, Term.closeAt, hf lvl (minCtx_app_left hc), ht lvl (minCtx_app_right hc)]
  | lam α t ih => simp [Term.fSubst, Term.closeAt, ih (lvl + 1) hc]

theorem fSubst_close_comm (hn: n < c)(hc: e.minCtx ≤ c.succ)(hv: v.minCtx ≤ c)
  : Term.fSubst n v (e.close c) = (Term.fSubst n v e).close c :=
  fSubst_close_comm_aux 0 hn hc hv


theorem fSubst_preserves
    {Γ Δ₁ Δ₂: List Ty}{α β f v}(hg: Γ = Δ₁ ++ Δ₂)(hf: Γ ⊢ f : β)(hv: Δ₂ ⊢ v : α)
    (n: Nat)(ty: Γ ⊢ .fvar n : α)
  : Γ ⊢ Term.fSubst n v f : β := by
  induction hf generalizing n v Δ₁ Δ₂ with
  | unit Γ => exact Wty.unit Γ
  | start Γ β =>
    show (β :: Γ) ⊢ if Γ.length = n then v else Term.fvar Γ.length : β
    if gn: Γ.length = n then
      suffices h: (Δ₁ ++ Δ₂) ⊢ v : β by simpa [gn, hg]
      have : α = β := eq_of_wty_head (gn ▸ ty)
      exact Wty.append_weak (this ▸ hv)
    else
      suffices h: (β :: Γ) ⊢ Term.fvar Γ.length : β by simpa [gn]
      exact Wty.start Γ β
  | @weak Γ β u δ h ih =>
    show (δ :: Γ) ⊢ Term.fSubst n v (Term.fvar u) : β
    if ng: n = Γ.length then
      suffices h: Γ ⊢ if u = n then v else Term.fvar u : β
        from Wty.cons_weak δ h
      have : u < n := ng ▸ lt_of_minCtx (minCtx_le_typed h)
      simpa [Nat.ne_of_lt this]
    else
      match Δ₁, Δ₂ with
      | [], [] => exact absurd hg (by simp)
      | [], δ₂::Δ₂ =>
        show (δ :: Γ) ⊢ if u = n then v else Term.fvar u : β
        if un: u = n then
          suffices h: (δ :: Γ) ⊢ v : β by simpa [un]
          have hg: δ = δ₂ ∧ Γ = [] ++ Δ₂ := by simp at hg; exact hg
          have ty: Γ ⊢ Term.fvar n : α := var_strn ty (fvar_lt_ctx (un ▸ h))
          have : Γ ⊢ Term.fSubst n (Term.fvar n) (Term.fvar u) : β :=
            have : ([] ++ Δ₂) ⊢ Term.fvar n : α := hg.2 ▸ ty
            ih hg.2 this n ty
          have : Γ ⊢ Term.fvar n : β :=
            by simp [Term.fSubst, un] at this; exact this
          have : α = β := eq_of_wty_eq ty this
          exact this ▸ hg.1 ▸ hg.2 ▸ hv
        else
          simp [un]
          exact Wty.weak δ h
      | δ₁::Δ₁, Δ₂ =>
        have : Γ = Δ₁ ++ Δ₂ := congrArg List.tail hg
        have us := fvar_lt_ctx ty
        exact Wty.cons_weak δ (ih this hv n (var_strn ty (by grind)))
  | @app Γ γ β f e hf he ihf ihe =>
    exact Wty.app (Term.fSubst n v f) (Term.fSubst n v e)
      (ihf hg hv n  ty) (ihe hg hv n  ty)
  | @lam Γ δ β e e' eq h ih =>
    show Γ ⊢ Term.lam δ (Term.fSubst n v e') : δ.arrow β
    have := calc
      v.minCtx ≤ Δ₂.length := minCtx_le_typed hv
      _        ≤ Γ.length  := hg ▸ List.length_append ▸ Nat.le_add_left Δ₂.length Δ₁.length
    have g₁: Term.fSubst n v e' = (Term.fSubst n v e).close Γ.length :=
      eq ▸ fSubst_close_comm (fvar_lt_ctx ty) (minCtx_le_typed h) this
    have g₂: (δ :: Γ) ⊢ Term.fSubst n v e : β :=
      @ih (δ :: Δ₁) Δ₂ v (congrArg (δ::·) hg) hv n (Wty.weak δ ty)
    exact Wty.lam (Term.fSubst n v e) _ g₁ g₂

theorem strn_fSubst_preserves
    {Γ Δ α β f v}(hg: Γ = α::Δ)(hf: Γ ⊢ f : β)(hv: Δ ⊢ v : α)
  : Δ ⊢ Term.fSubst Δ.length v f : β :=
  have : Γ ⊢ Term.fSubst Δ.length v f : β :=
    have : Γ = [α] ++ Δ := hg
    fSubst_preserves this hf hv Δ.length (hg ▸ Wty.start Δ α)
  have g₁: (α::Δ) ⊢ Term.fSubst Δ.length v f : β := hg ▸ this
  have : ¬Term.occurs Δ.length v := not_occurs_of_minCtx (minCtx_le_typed hv)
  have g₂: ¬Term.occurs Δ.length (Term.fSubst Δ.length v f) := not_occurs_fSubst this
  cons_strn α rfl g₂ g₁

-- And finally...

theorem type_preservation {Γ α e e'}(ht: Γ ⊢ e : α)(hr: e ⇀ e'): Γ ⊢ e' : α := by
  induction ht generalizing e' with
  | unit Γ => nomatch hr
  | start Γ α => nomatch hr
  | @weak Γ α e β h ih => nomatch hr
  | @app Γ α β f e hf he ihf ihe =>
    match hr with
    | .appL (f' := f') v hh => exact Wty.app f' v (ihf hh) he
    | .appR (v' := v') f hh => exact Wty.app f v' hf (ihe hh)
    | .redex α' e v =>
      match hf with
      | .lam e'' e' (eq: e' = e''.close (List.length Γ)) (hh: (α' :: Γ) ⊢ e'' : β) =>
      show Γ ⊢ e'.subst v : β
      have mc'' : e''.minCtx ≤ (α' :: Γ).length := minCtx_le_typed hh
      have mc': e'.minCtx ≤ List.length Γ :=
        eq ▸ close_minCtx e'' (List.length Γ) mc''
      have : (e''.close (List.length Γ)).open (List.length Γ) = e'' :=
        close_open_eq_self e'' (no_escape hh) Γ.length mc''
      suffices h:  Γ ⊢ Term.fSubst (List.length Γ) v e'' : β by
        rwa [subst_eq_open_fsubst e' v Γ.length mc', eq, this]
      have : α' :: Γ = α' :: Γ := rfl
      exact strn_fSubst_preserves this hh he
  | @lam Γ α β i o eq h ih =>
    match hr with
    | .lam (e' := e') _ (oe: o.minCtx = e'.minCtx)
        (hh: ∀l, o.minCtx ≤ l → o.open l ⇀ e'.open l) =>
      show Γ ⊢ Term.lam α e' : α.arrow β
      have oi: o.open Γ.length = i :=
        eq ▸ close_open_eq_self i (no_escape h) Γ.length (minCtx_le_typed h)
      have oc: o.minCtx ≤ Γ.length :=
        eq ▸ close_minCtx i Γ.length (minCtx_le_typed h)
      have ee': o.open Γ.length ⇀ e'.open Γ.length :=
        hh Γ.length oc
      have wty: (α :: Γ) ⊢ e'.open Γ.length : β := ih (oi ▸ ee')
      have : (e'.open Γ.length).close Γ.length = e' :=
        open_close_eq_self e' Γ.length (oe.symm ▸ oc)
      exact Wty.lam (e'.open Γ.length) e' this.symm wty
