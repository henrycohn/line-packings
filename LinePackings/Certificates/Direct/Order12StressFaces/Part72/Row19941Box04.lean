module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.box19941_4_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.box19941_4_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.box19941_4_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.box19941_4_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.box19941_4_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.box19941_4_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.box19941_4_gram142

/-! # Gram checks for row 19941 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_4_gram20 : Tree 12 := .split 0 0x0 4 11 (62993015669375) box19941_4_gram21 box19941_4_gram58
private theorem box19941_4_gram20_checked : box19941_4_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram20_run box19941_4_gram20_left_eq box19941_4_gram20_right_eq box19941_4_gram21_checked box19941_4_gram58_checked

def box19941_4_gram4 : Tree 12 := .split 0 0x0 3 11 (-157471987160356) box19941_4_gram5 box19941_4_gram20
private theorem box19941_4_gram4_checked : box19941_4_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram4_run box19941_4_gram4_left_eq box19941_4_gram4_right_eq box19941_4_gram5_checked box19941_4_gram20_checked

def box19941_4_gram3 : Tree 12 := .split 0 0x0 1 11 (62993015669375) box19941_4_gram4 box19941_4_gram69
private theorem box19941_4_gram3_checked : box19941_4_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram3_run box19941_4_gram3_left_eq box19941_4_gram3_right_eq box19941_4_gram4_checked box19941_4_gram69_checked

def box19941_4_gram2 : Tree 12 := .split 1 0x93b8 4 11 (110232501414865) box19941_4_gram3 box19941_4_gram94
private theorem box19941_4_gram2_checked : box19941_4_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram2_run box19941_4_gram2_left_eq box19941_4_gram2_right_eq box19941_4_gram3_checked box19941_4_gram94_checked

def box19941_4_gram1 : Tree 12 := .split 22 0x6120653270326032632032107253605275325021213042103210215321303210215321303210215321303210 3 11 (-110232501414866) box19941_4_gram2 box19941_4_gram113
private theorem box19941_4_gram1_checked : box19941_4_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram1_run box19941_4_gram1_left_eq box19941_4_gram1_right_eq box19941_4_gram2_checked box19941_4_gram113_checked

def box19941_4_gram0 : Tree 12 := .split 24 0x657161206153215360526032502121303210215332102153213032102153213032102153213032102153753121303210 1 11 (110232501414865) box19941_4_gram1 box19941_4_gram142
private theorem box19941_4_gram0_checked : box19941_4_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_start = true :=
  Tree.checkToFrom_split_eq box19941_4_gram0_run box19941_4_gram0_left_eq box19941_4_gram0_right_eq box19941_4_gram1_checked box19941_4_gram142_checked

def box19941_4 : CoherenceTree 12 := .box box19941_4_gram0

theorem box19941_4_checked : box19941_4.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (204526754952379, 204711472905845) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204711472905845)) (t := box19941_4_gram0)
    box19941_4_start_eq box19941_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
