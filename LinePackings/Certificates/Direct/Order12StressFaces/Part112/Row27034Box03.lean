module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.box27034_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.box27034_3_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.box27034_3_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.box27034_3_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.box27034_3_gram196
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.box27034_3_gram273
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.box27034_3_gram319
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.box27034_3_gram398

/-! # Gram checks for row 27034 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_3_gram7 : Tree 12 := .split 0 0x0 4 6 (-111046945961444) box27034_3_gram8 box27034_3_gram65
private theorem box27034_3_gram7_checked : box27034_3_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram7_run box27034_3_gram7_left_eq box27034_3_gram7_right_eq box27034_3_gram8_checked box27034_3_gram65_checked

def box27034_3_gram1 : Tree 12 := .split 0 0x0 0 11 (-80319276002627) box27034_3_gram2 box27034_3_gram7
private theorem box27034_3_gram1_checked : box27034_3_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram1_run box27034_3_gram1_left_eq box27034_3_gram1_right_eq box27034_3_gram2_checked box27034_3_gram7_checked

def box27034_3_gram195 : Tree 12 := .split 1 0x6120 4 6 (-111046945961444) box27034_3_gram196 box27034_3_gram273
private theorem box27034_3_gram195_checked : box27034_3_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram103_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram195_run box27034_3_gram195_left_eq box27034_3_gram195_right_eq box27034_3_gram196_checked box27034_3_gram273_checked

def box27034_3_gram103 : Tree 12 := .split 0 0x0 0 6 (111046945961443) box27034_3_gram104 box27034_3_gram195
private theorem box27034_3_gram103_checked : box27034_3_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram102_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram103_run box27034_3_gram103_left_eq box27034_3_gram103_right_eq box27034_3_gram104_checked box27034_3_gram195_checked

def box27034_3_gram318 : Tree 12 := .split 0 0x0 0 6 (111046945961443) box27034_3_gram319 box27034_3_gram398
private theorem box27034_3_gram318_checked : box27034_3_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram102_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram318_run box27034_3_gram318_left_eq box27034_3_gram318_right_eq box27034_3_gram319_checked box27034_3_gram398_checked

def box27034_3_gram102 : Tree 12 := .split 0 0x0 0 11 (110070659176621) box27034_3_gram103 box27034_3_gram318
private theorem box27034_3_gram102_checked : box27034_3_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram102_run box27034_3_gram102_left_eq box27034_3_gram102_right_eq box27034_3_gram103_checked box27034_3_gram318_checked

def box27034_3_gram0 : Tree 12 := .split 7 0x4210321021303210213032102130 0 11 (14875691586997) box27034_3_gram1 box27034_3_gram102
private theorem box27034_3_gram0_checked : box27034_3_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_start = true :=
  Tree.checkToFrom_split_eq box27034_3_gram0_run box27034_3_gram0_left_eq box27034_3_gram0_right_eq box27034_3_gram1_checked box27034_3_gram102_checked

def box27034_3 : CoherenceTree 12 := .box box27034_3_gram0

theorem box27034_3_checked : box27034_3.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27034_3_gram0)
    box27034_3_start_eq box27034_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
