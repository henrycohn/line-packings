module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.box12133_6_gram232

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_6_gram3 : Tree 12 := .split 1 0x4081 1 10 (66641564686244) box12133_6_gram4 box12133_6_gram27
private theorem box12133_6_gram3_checked : box12133_6_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram3_run box12133_6_gram3_left_eq box12133_6_gram3_right_eq box12133_6_gram4_checked box12133_6_gram27_checked

def box12133_6_gram2 : Tree 12 := .split 0 0x0 4 8 (97564173193809) box12133_6_gram3 box12133_6_gram68
private theorem box12133_6_gram2_checked : box12133_6_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram2_run box12133_6_gram2_left_eq box12133_6_gram2_right_eq box12133_6_gram3_checked box12133_6_gram68_checked

def box12133_6_gram71 : Tree 12 := .split 0 0x0 1 8 (160910657686000) box12133_6_gram72 box12133_6_gram115
private theorem box12133_6_gram71_checked : box12133_6_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram71_run box12133_6_gram71_left_eq box12133_6_gram71_right_eq box12133_6_gram72_checked box12133_6_gram115_checked

def box12133_6_gram70 : Tree 12 := .split 0 0x0 1 10 (66641564686244) box12133_6_gram71 box12133_6_gram146
private theorem box12133_6_gram70_checked : box12133_6_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram70_run box12133_6_gram70_left_eq box12133_6_gram70_right_eq box12133_6_gram71_checked box12133_6_gram146_checked

def box12133_6_gram69 : Tree 12 := .split 0 0x0 4 8 (97564173193809) box12133_6_gram70 box12133_6_gram193
private theorem box12133_6_gram69_checked : box12133_6_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram69_run box12133_6_gram69_left_eq box12133_6_gram69_right_eq box12133_6_gram70_checked box12133_6_gram193_checked

def box12133_6_gram1 : Tree 12 := .split 0 0x0 1 8 (115447380884958) box12133_6_gram2 box12133_6_gram69
private theorem box12133_6_gram1_checked : box12133_6_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram1_run box12133_6_gram1_left_eq box12133_6_gram1_right_eq box12133_6_gram2_checked box12133_6_gram69_checked

def box12133_6_gram194 : Tree 12 := .split 2 0x91a451a4 1 8 (115447380884958) box12133_6_gram195 box12133_6_gram232
private theorem box12133_6_gram194_checked : box12133_6_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram194_run box12133_6_gram194_left_eq box12133_6_gram194_right_eq box12133_6_gram195_checked box12133_6_gram232_checked

def box12133_6_gram0 : Tree 12 := .split 14 0x2130612032102130321021303210213032102130321084b9b083b173 1 10 (113219021286510) box12133_6_gram1 box12133_6_gram194
private theorem box12133_6_gram0_checked : box12133_6_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_start = true :=
  Tree.checkToFrom_split_eq box12133_6_gram0_run box12133_6_gram0_left_eq box12133_6_gram0_right_eq box12133_6_gram1_checked box12133_6_gram194_checked

def box12133_6 : CoherenceTree 12 := .box box12133_6_gram0

theorem box12133_6_checked : box12133_6.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12133_6_gram0)
    box12133_6_start_eq box12133_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
