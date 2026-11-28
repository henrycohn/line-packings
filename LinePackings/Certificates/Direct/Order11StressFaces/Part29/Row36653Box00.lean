module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.box36653_0_gram1
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.box36653_0_gram98
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.box36653_0_gram161
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.box36653_0_gram199
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.box36653_0_gram244

/-! # Gram checks for row 36653 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_0_gram97 : Tree 11 := .split 0 0x0 5 8 (-90596547554788) box36653_0_gram98 box36653_0_gram161
private theorem box36653_0_gram97_checked : box36653_0_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram96_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram97_run box36653_0_gram97_left_eq box36653_0_gram97_right_eq box36653_0_gram98_checked box36653_0_gram161_checked

def box36653_0_gram198 : Tree 11 := .split 0 0x0 5 8 (-90596547554788) box36653_0_gram199 box36653_0_gram244
private theorem box36653_0_gram198_checked : box36653_0_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram96_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram198_run box36653_0_gram198_left_eq box36653_0_gram198_right_eq box36653_0_gram199_checked box36653_0_gram244_checked

def box36653_0_gram96 : Tree 11 := .split 1 0x4051 0 8 (90596547554787) box36653_0_gram97 box36653_0_gram198
private theorem box36653_0_gram96_checked : box36653_0_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram96_run box36653_0_gram96_left_eq box36653_0_gram96_right_eq box36653_0_gram97_checked box36653_0_gram198_checked

def box36653_0_gram0 : Tree 11 := .split 4 0x3260603254a13260 0 5 (90596547554787) box36653_0_gram1 box36653_0_gram96
private theorem box36653_0_gram0_checked : box36653_0_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_start = true :=
  Tree.checkToFrom_split_eq box36653_0_gram0_run box36653_0_gram0_left_eq box36653_0_gram0_right_eq box36653_0_gram1_checked box36653_0_gram96_checked

def box36653_0 : CoherenceTree 11 := .box box36653_0_gram0

theorem box36653_0_checked : box36653_0.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box36653_0_gram0)
    box36653_0_start_eq box36653_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
