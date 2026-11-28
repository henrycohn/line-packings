module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram153
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.box5620_13_gram180

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_13_gram7 : Tree 12 := .split 3 0x726383967693 7 9 (-186300274118918) box5620_13_gram8 box5620_13_gram19
private theorem box5620_13_gram7_checked : box5620_13_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram7_run box5620_13_gram7_left_eq box5620_13_gram7_right_eq box5620_13_gram8_checked box5620_13_gram19_checked

def box5620_13_gram5 : Tree 12 := .split 0 0x0 3 9 (-169400943625679) box5620_13_gram6 box5620_13_gram7
private theorem box5620_13_gram5_checked : box5620_13_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram5_run box5620_13_gram5_left_eq box5620_13_gram5_right_eq box5620_13_gram6_checked box5620_13_gram7_checked

def box5620_13_gram4 : Tree 12 := .split 0 0x0 1 9 (68294863281353) box5620_13_gram5 box5620_13_gram42
private theorem box5620_13_gram4_checked : box5620_13_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram4_run box5620_13_gram4_left_eq box5620_13_gram4_right_eq box5620_13_gram5_checked box5620_13_gram42_checked

def box5620_13_gram46 : Tree 12 := .split 1 0x8396 7 9 (-140980850685607) box5620_13_gram47 box5620_13_gram70
private theorem box5620_13_gram46_checked : box5620_13_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram46_run box5620_13_gram46_left_eq box5620_13_gram46_right_eq box5620_13_gram47_checked box5620_13_gram70_checked

def box5620_13_gram44 : Tree 12 := .split 0 0x0 3 9 (-169400943625679) box5620_13_gram45 box5620_13_gram46
private theorem box5620_13_gram44_checked : box5620_13_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram44_run box5620_13_gram44_left_eq box5620_13_gram44_right_eq box5620_13_gram45_checked box5620_13_gram46_checked

def box5620_13_gram43 : Tree 12 := .split 1 0x7263 1 9 (68294863281353) box5620_13_gram44 box5620_13_gram95
private theorem box5620_13_gram43_checked : box5620_13_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram43_run box5620_13_gram43_left_eq box5620_13_gram43_right_eq box5620_13_gram44_checked box5620_13_gram95_checked

def box5620_13_gram3 : Tree 12 := .split 1 0x9843 7 9 (-163640562402262) box5620_13_gram4 box5620_13_gram43
private theorem box5620_13_gram3_checked : box5620_13_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram3_run box5620_13_gram3_left_eq box5620_13_gram3_right_eq box5620_13_gram4_checked box5620_13_gram43_checked

def box5620_13_gram2 : Tree 12 := .split 0 0x0 3 9 (-129841901415784) box5620_13_gram3 box5620_13_gram96
private theorem box5620_13_gram2_checked : box5620_13_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram2_run box5620_13_gram2_left_eq box5620_13_gram2_right_eq box5620_13_gram3_checked box5620_13_gram96_checked

def box5620_13_gram1 : Tree 12 := .split 13 0x3210213032103261213032106032326121303210326121303210 1 9 (108907434460378) box5620_13_gram2 box5620_13_gram103
private theorem box5620_13_gram1_checked : box5620_13_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram1_run box5620_13_gram1_left_eq box5620_13_gram1_right_eq box5620_13_gram2_checked box5620_13_gram103_checked

def box5620_13_gram110 : Tree 12 := .split 2 0x83969063 7 9 (-95661427252296) box5620_13_gram111 box5620_13_gram134
private theorem box5620_13_gram110_checked : box5620_13_gram110.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram110_run box5620_13_gram110_left_eq box5620_13_gram110_right_eq box5620_13_gram111_checked box5620_13_gram134_checked

def box5620_13_gram108 : Tree 12 := .split 0 0x0 3 9 (-169400943625679) box5620_13_gram109 box5620_13_gram110
private theorem box5620_13_gram108_checked : box5620_13_gram108.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram107_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram108_run box5620_13_gram108_left_eq box5620_13_gram108_right_eq box5620_13_gram109_checked box5620_13_gram110_checked

def box5620_13_gram107 : Tree 12 := .split 1 0x9173 1 9 (67609620450844) box5620_13_gram108 box5620_13_gram153
private theorem box5620_13_gram107_checked : box5620_13_gram107.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram107_run box5620_13_gram107_left_eq box5620_13_gram107_right_eq box5620_13_gram108_checked box5620_13_gram153_checked

def box5620_13_gram106 : Tree 12 := .split 2 0x72639843 7 9 (-73001715535640) box5620_13_gram107 box5620_13_gram154
private theorem box5620_13_gram106_checked : box5620_13_gram106.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram106_run box5620_13_gram106_left_eq box5620_13_gram106_right_eq box5620_13_gram107_checked box5620_13_gram154_checked

def box5620_13_gram105 : Tree 12 := .split 0 0x0 3 9 (-129841901415784) box5620_13_gram106 box5620_13_gram173
private theorem box5620_13_gram105_checked : box5620_13_gram105.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram104_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram105_run box5620_13_gram105_left_eq box5620_13_gram105_right_eq box5620_13_gram106_checked box5620_13_gram173_checked

def box5620_13_gram104 : Tree 12 := .split 19 0x3210213032103261213032103261213032103261213032106032326121303210326121303210 1 9 (108907434460378) box5620_13_gram105 box5620_13_gram180
private theorem box5620_13_gram104_checked : box5620_13_gram104.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram104_run box5620_13_gram104_left_eq box5620_13_gram104_right_eq box5620_13_gram105_checked box5620_13_gram180_checked

def box5620_13_gram0 : Tree 12 := .split 10 0x326121303210a295326121303210659232612130 7 9 (-118321138968951) box5620_13_gram1 box5620_13_gram104
private theorem box5620_13_gram0_checked : box5620_13_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_start = true :=
  Tree.checkToFrom_split_eq box5620_13_gram0_run box5620_13_gram0_left_eq box5620_13_gram0_right_eq box5620_13_gram1_checked box5620_13_gram104_checked

def box5620_13 : CoherenceTree 12 := .box box5620_13_gram0

theorem box5620_13_checked : box5620_13.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5620_13_gram0)
    box5620_13_start_eq box5620_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
