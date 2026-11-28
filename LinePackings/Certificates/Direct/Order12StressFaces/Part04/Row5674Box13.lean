module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.box5674_13_gram152

/-! # Gram checks for row 5674 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_13_gram7 : Tree 12 := .split 1 0x7263 1 9 (68294863281353) box5674_13_gram8 box5674_13_gram27
private theorem box5674_13_gram7_checked : box5674_13_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram7_run box5674_13_gram7_left_eq box5674_13_gram7_right_eq box5674_13_gram8_checked box5674_13_gram27_checked

def box5674_13_gram3 : Tree 12 := .split 0 0x0 7 9 (-163640562402262) box5674_13_gram4 box5674_13_gram7
private theorem box5674_13_gram3_checked : box5674_13_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram3_run box5674_13_gram3_left_eq box5674_13_gram3_right_eq box5674_13_gram4_checked box5674_13_gram7_checked

def box5674_13_gram2 : Tree 12 := .split 0 0x0 3 9 (-129841901415784) box5674_13_gram3 box5674_13_gram38
private theorem box5674_13_gram2_checked : box5674_13_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram2_run box5674_13_gram2_left_eq box5674_13_gram2_right_eq box5674_13_gram3_checked box5674_13_gram38_checked

def box5674_13_gram1 : Tree 12 := .split 18 0x321091626032213032103261213032103261213032612130321021303210326121303210 1 9 (108907434460378) box5674_13_gram2 box5674_13_gram49
private theorem box5674_13_gram1_checked : box5674_13_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram1_run box5674_13_gram1_left_eq box5674_13_gram1_right_eq box5674_13_gram2_checked box5674_13_gram49_checked

def box5674_13_gram58 : Tree 12 := .split 1 0x9063 7 9 (-95661427252296) box5674_13_gram59 box5674_13_gram78
private theorem box5674_13_gram58_checked : box5674_13_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram58_run box5674_13_gram58_left_eq box5674_13_gram58_right_eq box5674_13_gram59_checked box5674_13_gram78_checked

def box5674_13_gram56 : Tree 12 := .split 0 0x0 3 9 (-169400943625679) box5674_13_gram57 box5674_13_gram58
private theorem box5674_13_gram56_checked : box5674_13_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram56_run box5674_13_gram56_left_eq box5674_13_gram56_right_eq box5674_13_gram57_checked box5674_13_gram58_checked

def box5674_13_gram55 : Tree 12 := .split 0 0x0 1 9 (67609620450844) box5674_13_gram56 box5674_13_gram87
private theorem box5674_13_gram55_checked : box5674_13_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram55_run box5674_13_gram55_left_eq box5674_13_gram55_right_eq box5674_13_gram56_checked box5674_13_gram87_checked

def box5674_13_gram54 : Tree 12 := .split 0 0x0 7 9 (-73001715535640) box5674_13_gram55 box5674_13_gram96
private theorem box5674_13_gram54_checked : box5674_13_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram54_run box5674_13_gram54_left_eq box5674_13_gram54_right_eq box5674_13_gram55_checked box5674_13_gram96_checked

def box5674_13_gram53 : Tree 12 := .split 0 0x0 3 9 (-129841901415784) box5674_13_gram54 box5674_13_gram111
private theorem box5674_13_gram53_checked : box5674_13_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram53_run box5674_13_gram53_left_eq box5674_13_gram53_right_eq box5674_13_gram54_checked box5674_13_gram111_checked

def box5674_13_gram52 : Tree 12 := .split 21 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210 1 9 (108907434460378) box5674_13_gram53 box5674_13_gram152
private theorem box5674_13_gram52_checked : box5674_13_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram52_run box5674_13_gram52_left_eq box5674_13_gram52_right_eq box5674_13_gram53_checked box5674_13_gram152_checked

def box5674_13_gram0 : Tree 12 := .split 7 0x32612130321032612130b1636592 7 9 (-118321138968951) box5674_13_gram1 box5674_13_gram52
private theorem box5674_13_gram0_checked : box5674_13_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_start = true :=
  Tree.checkToFrom_split_eq box5674_13_gram0_run box5674_13_gram0_left_eq box5674_13_gram0_right_eq box5674_13_gram1_checked box5674_13_gram52_checked

def box5674_13 : CoherenceTree 12 := .box box5674_13_gram0

theorem box5674_13_checked : box5674_13.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5674_13_gram0)
    box5674_13_start_eq box5674_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
