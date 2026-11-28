module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.box12133_5_gram224

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_5_gram3 : Tree 12 := .split 1 0x4081 1 10 (65738790323292) box12133_5_gram4 box12133_5_gram27
private theorem box12133_5_gram3_checked : box12133_5_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram3_run box12133_5_gram3_left_eq box12133_5_gram3_right_eq box12133_5_gram4_checked box12133_5_gram27_checked

def box12133_5_gram2 : Tree 12 := .split 0 0x0 4 8 (96776882242099) box12133_5_gram3 box12133_5_gram66
private theorem box12133_5_gram2_checked : box12133_5_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram2_run box12133_5_gram2_left_eq box12133_5_gram2_right_eq box12133_5_gram3_checked box12133_5_gram66_checked

def box12133_5_gram69 : Tree 12 := .split 0 0x0 1 8 (160380393783412) box12133_5_gram70 box12133_5_gram111
private theorem box12133_5_gram69_checked : box12133_5_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram69_run box12133_5_gram69_left_eq box12133_5_gram69_right_eq box12133_5_gram70_checked box12133_5_gram111_checked

def box12133_5_gram138 : Tree 12 := .split 0 0x0 1 8 (160380393783412) box12133_5_gram139 box12133_5_gram170
private theorem box12133_5_gram138_checked : box12133_5_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram68_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram138_run box12133_5_gram138_left_eq box12133_5_gram138_right_eq box12133_5_gram139_checked box12133_5_gram170_checked

def box12133_5_gram68 : Tree 12 := .split 0 0x0 1 10 (65738790323292) box12133_5_gram69 box12133_5_gram138
private theorem box12133_5_gram68_checked : box12133_5_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram67_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram68_run box12133_5_gram68_left_eq box12133_5_gram68_right_eq box12133_5_gram69_checked box12133_5_gram138_checked

def box12133_5_gram67 : Tree 12 := .split 0 0x0 4 8 (96776882242099) box12133_5_gram68 box12133_5_gram185
private theorem box12133_5_gram67_checked : box12133_5_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram67_run box12133_5_gram67_left_eq box12133_5_gram67_right_eq box12133_5_gram68_checked box12133_5_gram185_checked

def box12133_5_gram1 : Tree 12 := .split 0 0x0 1 8 (114756288986714) box12133_5_gram2 box12133_5_gram67
private theorem box12133_5_gram1_checked : box12133_5_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram1_run box12133_5_gram1_left_eq box12133_5_gram1_right_eq box12133_5_gram2_checked box12133_5_gram67_checked

def box12133_5_gram186 : Tree 12 := .split 2 0x91a451a4 1 8 (114756288986714) box12133_5_gram187 box12133_5_gram224
private theorem box12133_5_gram186_checked : box12133_5_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram186_run box12133_5_gram186_left_eq box12133_5_gram186_right_eq box12133_5_gram187_checked box12133_5_gram224_checked

def box12133_5_gram0 : Tree 12 := .split 13 0x321021303210213032102130321021303210213084b9b083b173 1 10 (112494026408898) box12133_5_gram1 box12133_5_gram186
private theorem box12133_5_gram0_checked : box12133_5_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_start = true :=
  Tree.checkToFrom_split_eq box12133_5_gram0_run box12133_5_gram0_left_eq box12133_5_gram0_right_eq box12133_5_gram1_checked box12133_5_gram186_checked

def box12133_5 : CoherenceTree 12 := .box box12133_5_gram0

theorem box12133_5_checked : box12133_5.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12133_5_gram0)
    box12133_5_start_eq box12133_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
