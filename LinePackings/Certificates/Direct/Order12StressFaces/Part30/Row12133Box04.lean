module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram175
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.box12133_4_gram212

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_4_gram3 : Tree 12 := .split 1 0x4081 1 10 (64837470614226) box12133_4_gram4 box12133_4_gram25
private theorem box12133_4_gram3_checked : box12133_4_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram3_run box12133_4_gram3_left_eq box12133_4_gram3_right_eq box12133_4_gram4_checked box12133_4_gram25_checked

def box12133_4_gram2 : Tree 12 := .split 0 0x0 4 8 (95990748326034) box12133_4_gram3 box12133_4_gram62
private theorem box12133_4_gram2_checked : box12133_4_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram2_run box12133_4_gram2_left_eq box12133_4_gram2_right_eq box12133_4_gram3_checked box12133_4_gram62_checked

def box12133_4_gram65 : Tree 12 := .split 0 0x0 1 8 (159850790940001) box12133_4_gram66 box12133_4_gram105
private theorem box12133_4_gram65_checked : box12133_4_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram65_run box12133_4_gram65_left_eq box12133_4_gram65_right_eq box12133_4_gram66_checked box12133_4_gram105_checked

def box12133_4_gram64 : Tree 12 := .split 0 0x0 1 10 (64837470614226) box12133_4_gram65 box12133_4_gram132
private theorem box12133_4_gram64_checked : box12133_4_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram63_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram64_run box12133_4_gram64_left_eq box12133_4_gram64_right_eq box12133_4_gram65_checked box12133_4_gram132_checked

def box12133_4_gram63 : Tree 12 := .split 0 0x0 4 8 (95990748326034) box12133_4_gram64 box12133_4_gram173
private theorem box12133_4_gram63_checked : box12133_4_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram63_run box12133_4_gram63_left_eq box12133_4_gram63_right_eq box12133_4_gram64_checked box12133_4_gram173_checked

def box12133_4_gram1 : Tree 12 := .split 0 0x0 1 8 (114066519206825) box12133_4_gram2 box12133_4_gram63
private theorem box12133_4_gram1_checked : box12133_4_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram1_run box12133_4_gram1_left_eq box12133_4_gram1_right_eq box12133_4_gram2_checked box12133_4_gram63_checked

def box12133_4_gram174 : Tree 12 := .split 2 0x91a451a4 1 8 (114066519206825) box12133_4_gram175 box12133_4_gram212
private theorem box12133_4_gram174_checked : box12133_4_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram174_run box12133_4_gram174_left_eq box12133_4_gram174_right_eq box12133_4_gram175_checked box12133_4_gram212_checked

def box12133_4_gram0 : Tree 12 := .split 13 0x213032102130321021303210213032102130321084b9b083b173 1 10 (111770001300543) box12133_4_gram1 box12133_4_gram174
private theorem box12133_4_gram0_checked : box12133_4_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_start = true :=
  Tree.checkToFrom_split_eq box12133_4_gram0_run box12133_4_gram0_left_eq box12133_4_gram0_right_eq box12133_4_gram1_checked box12133_4_gram174_checked

def box12133_4 : CoherenceTree 12 := .box box12133_4_gram0

theorem box12133_4_checked : box12133_4.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12133_4_gram0)
    box12133_4_start_eq box12133_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
