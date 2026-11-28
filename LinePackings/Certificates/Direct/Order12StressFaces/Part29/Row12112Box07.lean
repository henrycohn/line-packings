module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram197
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram244
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram277
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram309
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram328
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram365
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram396
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram434
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram467
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.box12112_7_gram492

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_7_gram143 : Tree 12 := .split 0 0x0 2 3 (47444141232409) box12112_7_gram144 box12112_7_gram171
private theorem box12112_7_gram143_checked : box12112_7_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram109_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram143_run box12112_7_gram143_left_eq box12112_7_gram143_right_eq box12112_7_gram144_checked box12112_7_gram171_checked

def box12112_7_gram109 : Tree 12 := .split 1 0x6130 2 8 (-158290810099674) box12112_7_gram110 box12112_7_gram143
private theorem box12112_7_gram109_checked : box12112_7_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram109_run box12112_7_gram109_left_eq box12112_7_gram109_right_eq box12112_7_gram110_checked box12112_7_gram143_checked

def box12112_7_gram57 : Tree 12 := .split 1 0x6032 3 6 (-35992111396689) box12112_7_gram58 box12112_7_gram109
private theorem box12112_7_gram57_checked : box12112_7_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram57_run box12112_7_gram57_left_eq box12112_7_gram57_right_eq box12112_7_gram58_checked box12112_7_gram109_checked

def box12112_7_gram56 : Tree 12 := .split 1 0x3280 2 3 (77521922364859) box12112_7_gram57 box12112_7_gram194
private theorem box12112_7_gram56_checked : box12112_7_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram56_run box12112_7_gram56_left_eq box12112_7_gram56_right_eq box12112_7_gram57_checked box12112_7_gram194_checked

def box12112_7_gram196 : Tree 12 := .split 1 0x6032 3 6 (-35992111396689) box12112_7_gram197 box12112_7_gram244
private theorem box12112_7_gram196_checked : box12112_7_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram196_run box12112_7_gram196_left_eq box12112_7_gram196_right_eq box12112_7_gram197_checked box12112_7_gram244_checked

def box12112_7_gram195 : Tree 12 := .split 0 0x0 2 3 (83460772100742) box12112_7_gram196 box12112_7_gram277
private theorem box12112_7_gram195_checked : box12112_7_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram195_run box12112_7_gram195_left_eq box12112_7_gram195_right_eq box12112_7_gram196_checked box12112_7_gram277_checked

def box12112_7_gram55 : Tree 12 := .split 0 0x0 2 8 (-111315993433103) box12112_7_gram56 box12112_7_gram195
private theorem box12112_7_gram55_checked : box12112_7_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram55_run box12112_7_gram55_left_eq box12112_7_gram55_right_eq box12112_7_gram56_checked box12112_7_gram195_checked

def box12112_7_gram1 : Tree 12 := .split 0 0x0 3 6 (-84243659029276) box12112_7_gram2 box12112_7_gram55
private theorem box12112_7_gram1_checked : box12112_7_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram1_run box12112_7_gram1_left_eq box12112_7_gram1_right_eq box12112_7_gram2_checked box12112_7_gram55_checked

def box12112_7_gram308 : Tree 12 := .split 2 0x61306032 2 8 (-158290810099674) box12112_7_gram309 box12112_7_gram328
private theorem box12112_7_gram308_checked : box12112_7_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram307_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram308_run box12112_7_gram308_left_eq box12112_7_gram308_right_eq box12112_7_gram309_checked box12112_7_gram328_checked

def box12112_7_gram307 : Tree 12 := .split 0 0x0 3 6 (60510983868484) box12112_7_gram308 box12112_7_gram365
private theorem box12112_7_gram307_checked : box12112_7_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram306_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram307_run box12112_7_gram307_left_eq box12112_7_gram307_right_eq box12112_7_gram308_checked box12112_7_gram365_checked

def box12112_7_gram306 : Tree 12 := .split 1 0x3280 2 3 (77521922364859) box12112_7_gram307 box12112_7_gram396
private theorem box12112_7_gram306_checked : box12112_7_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram306_run box12112_7_gram306_left_eq box12112_7_gram306_right_eq box12112_7_gram307_checked box12112_7_gram396_checked

def box12112_7_gram433 : Tree 12 := .split 0 0x0 2 3 (83627175105542) box12112_7_gram434 box12112_7_gram467
private theorem box12112_7_gram433_checked : box12112_7_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram433_run box12112_7_gram433_left_eq box12112_7_gram433_right_eq box12112_7_gram434_checked box12112_7_gram467_checked

def box12112_7_gram305 : Tree 12 := .split 0 0x0 2 8 (-111315993433103) box12112_7_gram306 box12112_7_gram433
private theorem box12112_7_gram305_checked : box12112_7_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram304_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram305_run box12112_7_gram305_left_eq box12112_7_gram305_right_eq box12112_7_gram306_checked box12112_7_gram433_checked

def box12112_7_gram304 : Tree 12 := .split 0 0x0 3 6 (108762531501071) box12112_7_gram305 box12112_7_gram492
private theorem box12112_7_gram304_checked : box12112_7_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram304_run box12112_7_gram304_left_eq box12112_7_gram304_right_eq box12112_7_gram305_checked box12112_7_gram492_checked

def box12112_7_gram0 : Tree 12 := .split 3 0xb38740316320 3 6 (12259436235898) box12112_7_gram1 box12112_7_gram304
private theorem box12112_7_gram0_checked : box12112_7_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_start = true :=
  Tree.checkToFrom_split_eq box12112_7_gram0_run box12112_7_gram0_left_eq box12112_7_gram0_right_eq box12112_7_gram1_checked box12112_7_gram304_checked

def box12112_7 : CoherenceTree 12 := .box box12112_7_gram0

theorem box12112_7_checked : box12112_7.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (205080908812778, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (205080908812778, 205265626766245)) (t := box12112_7_gram0)
    box12112_7_start_eq box12112_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
