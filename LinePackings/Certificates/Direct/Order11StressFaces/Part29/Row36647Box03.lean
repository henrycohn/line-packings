module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram5
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram32
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram39
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram72
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram109
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram124
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram141
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram153
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram184
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram221
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram234
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram257
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram285
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram330
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram355
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram382
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram391
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.box36647_3_gram406

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_3_gram4 : Tree 11 := .split 0 0x0 4 6 (-144482044541166) box36647_3_gram5 box36647_3_gram32
private theorem box36647_3_gram4_checked : box36647_3_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram4_run box36647_3_gram4_left_eq box36647_3_gram4_right_eq box36647_3_gram5_checked box36647_3_gram32_checked

def box36647_3_gram3 : Tree 11 := .split 1 0xa265 4 5 (41571745234831) box36647_3_gram4 box36647_3_gram39
private theorem box36647_3_gram3_checked : box36647_3_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram3_run box36647_3_gram3_left_eq box36647_3_gram3_right_eq box36647_3_gram4_checked box36647_3_gram39_checked

def box36647_3_gram108 : Tree 11 := .split 1 0xa496 4 5 (67299320061414) box36647_3_gram109 box36647_3_gram124
private theorem box36647_3_gram108_checked : box36647_3_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram107_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram108_run box36647_3_gram108_left_eq box36647_3_gram108_right_eq box36647_3_gram109_checked box36647_3_gram124_checked

def box36647_3_gram107 : Tree 11 := .split 0 0x0 4 6 (-144482044541166) box36647_3_gram108 box36647_3_gram141
private theorem box36647_3_gram107_checked : box36647_3_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram71_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram107_run box36647_3_gram107_left_eq box36647_3_gram107_right_eq box36647_3_gram108_checked box36647_3_gram141_checked

def box36647_3_gram71 : Tree 11 := .split 2 0x21a5a265 4 5 (41571745234831) box36647_3_gram72 box36647_3_gram107
private theorem box36647_3_gram71_checked : box36647_3_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram70_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram71_run box36647_3_gram71_left_eq box36647_3_gram71_right_eq box36647_3_gram72_checked box36647_3_gram107_checked

def box36647_3_gram152 : Tree 11 := .split 1 0x8694 5 6 (170209619367749) box36647_3_gram153 box36647_3_gram184
private theorem box36647_3_gram152_checked : box36647_3_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram151_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram152_run box36647_3_gram152_left_eq box36647_3_gram152_right_eq box36647_3_gram153_checked box36647_3_gram184_checked

def box36647_3_gram151 : Tree 11 := .split 1 0xa451 4 6 (-144482044541166) box36647_3_gram152 box36647_3_gram221
private theorem box36647_3_gram151_checked : box36647_3_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram150_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram151_run box36647_3_gram151_left_eq box36647_3_gram151_right_eq box36647_3_gram152_checked box36647_3_gram221_checked

def box36647_3_gram150 : Tree 11 := .split 7 0x5062605295a69276506276526052 4 5 (41571745234831) box36647_3_gram151 box36647_3_gram234
private theorem box36647_3_gram150_checked : box36647_3_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram70_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram150_run box36647_3_gram150_left_eq box36647_3_gram150_right_eq box36647_3_gram151_checked box36647_3_gram234_checked

def box36647_3_gram70 : Tree 11 := .split 0 0x0 5 6 (144482044541165) box36647_3_gram71 box36647_3_gram150
private theorem box36647_3_gram70_checked : box36647_3_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram70_run box36647_3_gram70_left_eq box36647_3_gram70_right_eq box36647_3_gram71_checked box36647_3_gram150_checked

def box36647_3_gram2 : Tree 11 := .split 0 0x0 5 6 (93026894887998) box36647_3_gram3 box36647_3_gram70
private theorem box36647_3_gram2_checked : box36647_3_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram2_run box36647_3_gram2_left_eq box36647_3_gram2_right_eq box36647_3_gram3_checked box36647_3_gram70_checked

def box36647_3_gram1 : Tree 11 := .split 1 0x4251 4 6 (-93026894887999) box36647_3_gram2 box36647_3_gram257
private theorem box36647_3_gram1_checked : box36647_3_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram1_run box36647_3_gram1_left_eq box36647_3_gram1_right_eq box36647_3_gram2_checked box36647_3_gram257_checked

def box36647_3_gram284 : Tree 11 := .split 0 0x0 4 5 (144482044541165) box36647_3_gram285 box36647_3_gram330
private theorem box36647_3_gram284_checked : box36647_3_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram283_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram284_run box36647_3_gram284_left_eq box36647_3_gram284_right_eq box36647_3_gram285_checked box36647_3_gram330_checked

def box36647_3_gram354 : Tree 11 := .split 0 0x0 5 6 (144482044541165) box36647_3_gram355 box36647_3_gram382
private theorem box36647_3_gram354_checked : box36647_3_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram353_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram354_run box36647_3_gram354_left_eq box36647_3_gram354_right_eq box36647_3_gram355_checked box36647_3_gram382_checked

def box36647_3_gram353 : Tree 11 := .split 0 0x0 4 5 (144482044541165) box36647_3_gram354 box36647_3_gram391
private theorem box36647_3_gram353_checked : box36647_3_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram283_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram353_run box36647_3_gram353_left_eq box36647_3_gram353_right_eq box36647_3_gram354_checked box36647_3_gram391_checked

def box36647_3_gram283 : Tree 11 := .split 0 0x0 5 6 (93026894887998) box36647_3_gram284 box36647_3_gram353
private theorem box36647_3_gram283_checked : box36647_3_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram282_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram283_run box36647_3_gram283_left_eq box36647_3_gram283_right_eq box36647_3_gram284_checked box36647_3_gram353_checked

def box36647_3_gram282 : Tree 11 := .split 2 0xa4515041 4 6 (-93026894887999) box36647_3_gram283 box36647_3_gram406
private theorem box36647_3_gram282_checked : box36647_3_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram282_run box36647_3_gram282_left_eq box36647_3_gram282_right_eq box36647_3_gram283_checked box36647_3_gram406_checked

def box36647_3_gram0 : Tree 11 := .split 1 0x3270 4 5 (93026894887998) box36647_3_gram1 box36647_3_gram282
private theorem box36647_3_gram0_checked : box36647_3_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_start = true :=
  Tree.checkToFrom_split_eq box36647_3_gram0_run box36647_3_gram0_left_eq box36647_3_gram0_right_eq box36647_3_gram1_checked box36647_3_gram282_checked

def box36647_3 : CoherenceTree 11 := .box box36647_3_gram0

theorem box36647_3_checked : box36647_3.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (195507329128337, 195937194194333) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (195507329128337, 195937194194333)) (t := box36647_3_gram0)
    box36647_3_start_eq box36647_3_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
