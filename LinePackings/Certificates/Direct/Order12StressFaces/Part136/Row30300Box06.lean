module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.box30300_6_gram118

/-! # Gram checks for row 30300 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_6_gram22 : Tree 12 := .split 0 0x0 4 5 (89930292986377) box30300_6_gram23 box30300_6_gram36
private theorem box30300_6_gram22_checked : box30300_6_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram22_run box30300_6_gram22_left_eq box30300_6_gram22_right_eq box30300_6_gram23_checked box30300_6_gram36_checked

def box30300_6_gram6 : Tree 12 := .split 0 0x0 5 6 (62929221345545) box30300_6_gram7 box30300_6_gram22
private theorem box30300_6_gram6_checked : box30300_6_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram6_run box30300_6_gram6_left_eq box30300_6_gram6_right_eq box30300_6_gram7_checked box30300_6_gram22_checked

def box30300_6_gram2 : Tree 12 := .split 0 0x0 4 5 (66641564686244) box30300_6_gram3 box30300_6_gram6
private theorem box30300_6_gram2_checked : box30300_6_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram2_run box30300_6_gram2_left_eq box30300_6_gram2_right_eq box30300_6_gram3_checked box30300_6_gram6_checked

def box30300_6_gram1 : Tree 12 := .split 0 0x0 5 6 (105794334605112) box30300_6_gram2 box30300_6_gram63
private theorem box30300_6_gram1_checked : box30300_6_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram1_run box30300_6_gram1_left_eq box30300_6_gram1_right_eq box30300_6_gram2_checked box30300_6_gram63_checked

def box30300_6_gram92 : Tree 12 := .split 0 0x0 5 6 (49030819667343) box30300_6_gram93 box30300_6_gram102
private theorem box30300_6_gram92_checked : box30300_6_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram91_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram92_run box30300_6_gram92_left_eq box30300_6_gram92_right_eq box30300_6_gram93_checked box30300_6_gram102_checked

def box30300_6_gram91 : Tree 12 := .split 1 0x5486 4 5 (144439986085920) box30300_6_gram92 box30300_6_gram115
private theorem box30300_6_gram91_checked : box30300_6_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram90_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram91_run box30300_6_gram91_left_eq box30300_6_gram91_right_eq box30300_6_gram92_checked box30300_6_gram115_checked

def box30300_6_gram90 : Tree 12 := .split 3 0x5320a2545041 5 6 (77997531248709) box30300_6_gram91 box30300_6_gram118
private theorem box30300_6_gram90_checked : box30300_6_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram90_run box30300_6_gram90_left_eq box30300_6_gram90_right_eq box30300_6_gram91_checked box30300_6_gram118_checked

def box30300_6_gram0 : Tree 12 := .split 4 0x3260603296b8b498 4 5 (113219021286510) box30300_6_gram1 box30300_6_gram90
private theorem box30300_6_gram0_checked : box30300_6_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_start = true :=
  Tree.checkToFrom_split_eq box30300_6_gram0_run box30300_6_gram0_left_eq box30300_6_gram0_right_eq box30300_6_gram1_checked box30300_6_gram90_checked

def box30300_6 : CoherenceTree 12 := .box box30300_6_gram0

theorem box30300_6_checked : box30300_6.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30300_6_gram0)
    box30300_6_start_eq box30300_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
