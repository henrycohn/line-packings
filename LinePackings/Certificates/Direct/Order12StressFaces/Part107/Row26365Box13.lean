module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.box26365_13_gram140

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_13_gram23 : Tree 12 := .split 0 0x0 2 4 (-122399335048425) box26365_13_gram24 box26365_13_gram35
private theorem box26365_13_gram23_checked : box26365_13_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram23_run box26365_13_gram23_left_eq box26365_13_gram23_right_eq box26365_13_gram24_checked box26365_13_gram35_checked

def box26365_13_gram5 : Tree 12 := .split 0 0x0 2 9 (-186300274118918) box26365_13_gram6 box26365_13_gram23
private theorem box26365_13_gram5_checked : box26365_13_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram5_run box26365_13_gram5_left_eq box26365_13_gram5_right_eq box26365_13_gram6_checked box26365_13_gram23_checked

def box26365_13_gram3 : Tree 12 := .split 0 0x0 2 4 (-137760586869236) box26365_13_gram4 box26365_13_gram5
private theorem box26365_13_gram3_checked : box26365_13_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram3_run box26365_13_gram3_left_eq box26365_13_gram3_right_eq box26365_13_gram4_checked box26365_13_gram5_checked

def box26365_13_gram57 : Tree 12 := .split 2 0xa297a165 2 4 (-122399335048425) box26365_13_gram58 box26365_13_gram69
private theorem box26365_13_gram57_checked : box26365_13_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram57_run box26365_13_gram57_left_eq box26365_13_gram57_right_eq box26365_13_gram58_checked box26365_13_gram69_checked

def box26365_13_gram56 : Tree 12 := .split 0 0x0 2 9 (-140980850685607) box26365_13_gram57 box26365_13_gram92
private theorem box26365_13_gram56_checked : box26365_13_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram56_run box26365_13_gram56_left_eq box26365_13_gram56_right_eq box26365_13_gram57_checked box26365_13_gram92_checked

def box26365_13_gram54 : Tree 12 := .split 0 0x0 2 4 (-137760586869236) box26365_13_gram55 box26365_13_gram56
private theorem box26365_13_gram54_checked : box26365_13_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram54_run box26365_13_gram54_left_eq box26365_13_gram54_right_eq box26365_13_gram55_checked box26365_13_gram56_checked

def box26365_13_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-163640562402262) box26365_13_gram3 box26365_13_gram54
private theorem box26365_13_gram2_checked : box26365_13_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram2_run box26365_13_gram2_left_eq box26365_13_gram2_right_eq box26365_13_gram3_checked box26365_13_gram54_checked

def box26365_13_gram1 : Tree 12 := .split 0 0x0 2 4 (-107038083227613) box26365_13_gram2 box26365_13_gram107
private theorem box26365_13_gram1_checked : box26365_13_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram1_run box26365_13_gram1_left_eq box26365_13_gram1_right_eq box26365_13_gram2_checked box26365_13_gram107_checked

def box26365_13_gram0 : Tree 12 := .split 9 0x9640a39454939043b3826081526180618531 2 9 (-118321138968951) box26365_13_gram1 box26365_13_gram140
private theorem box26365_13_gram0_checked : box26365_13_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_start = true :=
  Tree.checkToFrom_split_eq box26365_13_gram0_run box26365_13_gram0_left_eq box26365_13_gram0_right_eq box26365_13_gram1_checked box26365_13_gram140_checked

def box26365_13 : CoherenceTree 12 := .box box26365_13_gram0

theorem box26365_13_checked : box26365_13.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26365_13_gram0)
    box26365_13_start_eq box26365_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
