module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.box12133_1_gram188

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_1_gram3 : Tree 12 := .split 1 0x4081 1 10 (62142239410324) box12133_1_gram4 box12133_1_gram23
private theorem box12133_1_gram3_checked : box12133_1_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram3_run box12133_1_gram3_left_eq box12133_1_gram3_right_eq box12133_1_gram4_checked box12133_1_gram23_checked

def box12133_1_gram2 : Tree 12 := .split 0 0x0 4 8 (93639293047800) box12133_1_gram3 box12133_1_gram54
private theorem box12133_1_gram2_checked : box12133_1_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram2_run box12133_1_gram2_left_eq box12133_1_gram2_right_eq box12133_1_gram3_checked box12133_1_gram54_checked

def box12133_1_gram57 : Tree 12 := .split 0 0x0 1 8 (158265958901298) box12133_1_gram58 box12133_1_gram87
private theorem box12133_1_gram57_checked : box12133_1_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram56_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram57_run box12133_1_gram57_left_eq box12133_1_gram57_right_eq box12133_1_gram58_checked box12133_1_gram87_checked

def box12133_1_gram56 : Tree 12 := .split 0 0x0 1 10 (62142239410324) box12133_1_gram57 box12133_1_gram110
private theorem box12133_1_gram56_checked : box12133_1_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram55_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram56_run box12133_1_gram56_left_eq box12133_1_gram56_right_eq box12133_1_gram57_checked box12133_1_gram110_checked

def box12133_1_gram55 : Tree 12 := .split 0 0x0 4 8 (93639293047800) box12133_1_gram56 box12133_1_gram149
private theorem box12133_1_gram55_checked : box12133_1_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram55_run box12133_1_gram55_left_eq box12133_1_gram55_right_eq box12133_1_gram56_checked box12133_1_gram149_checked

def box12133_1_gram1 : Tree 12 := .split 0 0x0 1 8 (112005162850217) box12133_1_gram2 box12133_1_gram55
private theorem box12133_1_gram1_checked : box12133_1_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram1_run box12133_1_gram1_left_eq box12133_1_gram1_right_eq box12133_1_gram2_checked box12133_1_gram55_checked

def box12133_1_gram150 : Tree 12 := .split 3 0x91a451a4a041 1 8 (112005162850217) box12133_1_gram151 box12133_1_gram188
private theorem box12133_1_gram150_checked : box12133_1_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram150_run box12133_1_gram150_left_eq box12133_1_gram150_right_eq box12133_1_gram151_checked box12133_1_gram188_checked

def box12133_1_gram0 : Tree 12 := .split 13 0x612032102130321021303210213032102130321084b9b083b173 1 10 (109603744591009) box12133_1_gram1 box12133_1_gram150
private theorem box12133_1_gram0_checked : box12133_1_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_start = true :=
  Tree.checkToFrom_split_eq box12133_1_gram0_run box12133_1_gram0_left_eq box12133_1_gram0_right_eq box12133_1_gram1_checked box12133_1_gram150_checked

def box12133_1 : CoherenceTree 12 := .box box12133_1_gram0

theorem box12133_1_checked : box12133_1.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12133_1_gram0)
    box12133_1_start_eq box12133_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
