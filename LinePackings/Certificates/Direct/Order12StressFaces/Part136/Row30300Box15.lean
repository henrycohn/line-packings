module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.box30300_15_gram168

/-! # Gram checks for row 30300 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_15_gram6 : Tree 12 := .split 1 0x9154 5 6 (49196646574257) box30300_15_gram7 box30300_15_gram10
private theorem box30300_15_gram6_checked : box30300_15_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram6_run box30300_15_gram6_left_eq box30300_15_gram6_right_eq box30300_15_gram7_checked box30300_15_gram10_checked

def box30300_15_gram21 : Tree 12 := .split 1 0x9154 5 6 (49196646574257) box30300_15_gram22 box30300_15_gram25
private theorem box30300_15_gram21_checked : box30300_15_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram21_run box30300_15_gram21_left_eq box30300_15_gram21_right_eq box30300_15_gram22_checked box30300_15_gram25_checked

def box30300_15_gram5 : Tree 12 := .split 1 0x5362 4 5 (91621142511007) box30300_15_gram6 box30300_15_gram21
private theorem box30300_15_gram5_checked : box30300_15_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram5_run box30300_15_gram5_left_eq box30300_15_gram5_right_eq box30300_15_gram6_checked box30300_15_gram21_checked

def box30300_15_gram57 : Tree 12 := .split 0 0x0 4 5 (81330347418106) box30300_15_gram58 box30300_15_gram71
private theorem box30300_15_gram57_checked : box30300_15_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram57_run box30300_15_gram57_left_eq box30300_15_gram57_right_eq box30300_15_gram58_checked box30300_15_gram71_checked

def box30300_15_gram39 : Tree 12 := .split 1 0x9154 5 6 (87837195815569) box30300_15_gram40 box30300_15_gram57
private theorem box30300_15_gram39_checked : box30300_15_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram39_run box30300_15_gram39_left_eq box30300_15_gram39_right_eq box30300_15_gram40_checked box30300_15_gram57_checked

def box30300_15_gram87 : Tree 12 := .split 1 0x5362 4 5 (101911937603908) box30300_15_gram88 box30300_15_gram99
private theorem box30300_15_gram87_checked : box30300_15_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram87_run box30300_15_gram87_left_eq box30300_15_gram87_right_eq box30300_15_gram88_checked box30300_15_gram99_checked

def box30300_15_gram86 : Tree 12 := .split 2 0xa654a254 5 6 (87837195815569) box30300_15_gram87 box30300_15_gram108
private theorem box30300_15_gram86_checked : box30300_15_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram86_run box30300_15_gram86_left_eq box30300_15_gram86_right_eq box30300_15_gram87_checked box30300_15_gram108_checked

def box30300_15_gram38 : Tree 12 := .split 0 0x0 4 5 (91621142511007) box30300_15_gram39 box30300_15_gram86
private theorem box30300_15_gram38_checked : box30300_15_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram38_run box30300_15_gram38_left_eq box30300_15_gram38_right_eq box30300_15_gram39_checked box30300_15_gram86_checked

def box30300_15_gram4 : Tree 12 := .split 3 0xb194b4659154 5 6 (68516921194913) box30300_15_gram5 box30300_15_gram38
private theorem box30300_15_gram4_checked : box30300_15_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram4_run box30300_15_gram4_left_eq box30300_15_gram4_right_eq box30300_15_gram5_checked box30300_15_gram38_checked

def box30300_15_gram2 : Tree 12 := .split 0 0x0 4 5 (71039552325205) box30300_15_gram3 box30300_15_gram4
private theorem box30300_15_gram2_checked : box30300_15_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram2_run box30300_15_gram2_left_eq box30300_15_gram2_right_eq box30300_15_gram3_checked box30300_15_gram4_checked

def box30300_15_gram1 : Tree 12 := .split 0 0x0 5 6 (107157470436225) box30300_15_gram2 box30300_15_gram121
private theorem box30300_15_gram1_checked : box30300_15_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram1_run box30300_15_gram1_left_eq box30300_15_gram1_right_eq box30300_15_gram2_checked box30300_15_gram121_checked

def box30300_15_gram140 : Tree 12 := .split 6 0x326053105486316553625062 4 5 (132697834575949) box30300_15_gram141 box30300_15_gram150
private theorem box30300_15_gram140_checked : box30300_15_gram140.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram139_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram140_run box30300_15_gram140_left_eq box30300_15_gram140_right_eq box30300_15_gram141_checked box30300_15_gram150_checked

def box30300_15_gram153 : Tree 12 := .split 1 0x5486 4 5 (126006950153860) box30300_15_gram154 box30300_15_gram167
private theorem box30300_15_gram153_checked : box30300_15_gram153.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram139_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram153_run box30300_15_gram153_left_eq box30300_15_gram153_right_eq box30300_15_gram154_checked box30300_15_gram167_checked

def box30300_15_gram139 : Tree 12 := .split 0 0x0 5 6 (55800634657016) box30300_15_gram140 box30300_15_gram153
private theorem box30300_15_gram139_checked : box30300_15_gram139.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram138_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram139_run box30300_15_gram139_left_eq box30300_15_gram139_right_eq box30300_15_gram140_checked box30300_15_gram153_checked

def box30300_15_gram138 : Tree 12 := .split 8 0x314040515486b465a254504265415041 5 6 (81724897360431) box30300_15_gram139 box30300_15_gram168
private theorem box30300_15_gram138_checked : box30300_15_gram138.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram138_run box30300_15_gram138_left_eq box30300_15_gram138_right_eq box30300_15_gram139_checked box30300_15_gram168_checked

def box30300_15_gram0 : Tree 12 := .split 6 0x53206032326096b87263b063 4 5 (112202732696809) box30300_15_gram1 box30300_15_gram138
private theorem box30300_15_gram0_checked : box30300_15_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_start = true :=
  Tree.checkToFrom_split_eq box30300_15_gram0_run box30300_15_gram0_left_eq box30300_15_gram0_right_eq box30300_15_gram1_checked box30300_15_gram138_checked

def box30300_15 : CoherenceTree 12 := .box box30300_15_gram0

theorem box30300_15_checked : box30300_15.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30300_15_gram0)
    box30300_15_start_eq box30300_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
