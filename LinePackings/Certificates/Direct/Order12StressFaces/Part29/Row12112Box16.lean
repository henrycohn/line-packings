module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram237
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram274
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram277
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram342
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram348
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram375
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram396
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram399
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram435
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram459
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram497
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram520
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram540
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram551
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram578
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram603
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram644
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram669
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.box12112_16_gram712

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_16_gram72 : Tree 12 := .split 0 0x0 2 8 (-160753824860105) box12112_16_gram73 box12112_16_gram88
private theorem box12112_16_gram72_checked : box12112_16_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram71_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram72_run box12112_16_gram72_left_eq box12112_16_gram72_right_eq box12112_16_gram73_checked box12112_16_gram88_checked

def box12112_16_gram180 : Tree 12 := .split 1 0x2130 3 6 (-7946248382199) box12112_16_gram181 box12112_16_gram214
private theorem box12112_16_gram180_checked : box12112_16_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram180_run box12112_16_gram180_left_eq box12112_16_gram180_right_eq box12112_16_gram181_checked box12112_16_gram214_checked

def box12112_16_gram179 : Tree 12 := .split 0 0x0 2 3 (49987141502239) box12112_16_gram180 box12112_16_gram237
private theorem box12112_16_gram179_checked : box12112_16_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram145_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram179_run box12112_16_gram179_left_eq box12112_16_gram179_right_eq box12112_16_gram180_checked box12112_16_gram237_checked

def box12112_16_gram145 : Tree 12 := .split 1 0x6130 2 8 (-160753824860105) box12112_16_gram146 box12112_16_gram179
private theorem box12112_16_gram145_checked : box12112_16_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram145_run box12112_16_gram145_left_eq box12112_16_gram145_right_eq box12112_16_gram146_checked box12112_16_gram179_checked

def box12112_16_gram71 : Tree 12 := .split 1 0x6032 3 6 (-31821174685492) box12112_16_gram72 box12112_16_gram145
private theorem box12112_16_gram71_checked : box12112_16_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram71_run box12112_16_gram71_left_eq box12112_16_gram71_right_eq box12112_16_gram72_checked box12112_16_gram145_checked

def box12112_16_gram70 : Tree 12 := .split 1 0x3280 2 3 (77743248606387) box12112_16_gram71 box12112_16_gram274
private theorem box12112_16_gram70_checked : box12112_16_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram69_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram70_run box12112_16_gram70_left_eq box12112_16_gram70_right_eq box12112_16_gram71_checked box12112_16_gram274_checked

def box12112_16_gram347 : Tree 12 := .split 2 0x61306032 3 6 (-7946248382199) box12112_16_gram348 box12112_16_gram375
private theorem box12112_16_gram347_checked : box12112_16_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram347_run box12112_16_gram347_left_eq box12112_16_gram347_right_eq box12112_16_gram348_checked box12112_16_gram375_checked

def box12112_16_gram341 : Tree 12 := .split 0 0x0 2 3 (54670428252506) box12112_16_gram342 box12112_16_gram347
private theorem box12112_16_gram341_checked : box12112_16_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram340_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram341_run box12112_16_gram341_left_eq box12112_16_gram341_right_eq box12112_16_gram342_checked box12112_16_gram347_checked

def box12112_16_gram340 : Tree 12 := .split 1 0x6130 2 8 (-68405297885430) box12112_16_gram341 box12112_16_gram396
private theorem box12112_16_gram340_checked : box12112_16_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram276_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram340_run box12112_16_gram340_left_eq box12112_16_gram340_right_eq box12112_16_gram341_checked box12112_16_gram396_checked

def box12112_16_gram276 : Tree 12 := .split 1 0x6032 3 6 (-31821174685492) box12112_16_gram277 box12112_16_gram340
private theorem box12112_16_gram276_checked : box12112_16_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram275_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram276_run box12112_16_gram276_left_eq box12112_16_gram276_right_eq box12112_16_gram277_checked box12112_16_gram340_checked

def box12112_16_gram275 : Tree 12 := .split 0 0x0 2 3 (87109822106921) box12112_16_gram276 box12112_16_gram399
private theorem box12112_16_gram275_checked : box12112_16_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram275_run box12112_16_gram275_left_eq box12112_16_gram275_right_eq box12112_16_gram276_checked box12112_16_gram399_checked

def box12112_16_gram69 : Tree 12 := .split 0 0x0 2 8 (-114579561372767) box12112_16_gram70 box12112_16_gram275
private theorem box12112_16_gram69_checked : box12112_16_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram69_run box12112_16_gram69_left_eq box12112_16_gram69_right_eq box12112_16_gram70_checked box12112_16_gram275_checked

def box12112_16_gram1 : Tree 12 := .split 0 0x0 3 6 (-79571027292078) box12112_16_gram2 box12112_16_gram69
private theorem box12112_16_gram1_checked : box12112_16_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram1_run box12112_16_gram1_left_eq box12112_16_gram1_right_eq box12112_16_gram2_checked box12112_16_gram69_checked

def box12112_16_gram496 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (39803604224388) box12112_16_gram497 box12112_16_gram520
private theorem box12112_16_gram496_checked : box12112_16_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram458_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram496_run box12112_16_gram496_left_eq box12112_16_gram496_right_eq box12112_16_gram497_checked box12112_16_gram520_checked

def box12112_16_gram458 : Tree 12 := .split 0 0x0 2 3 (49987141502239) box12112_16_gram459 box12112_16_gram496
private theorem box12112_16_gram458_checked : box12112_16_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram458_run box12112_16_gram458_left_eq box12112_16_gram458_right_eq box12112_16_gram459_checked box12112_16_gram496_checked

def box12112_16_gram434 : Tree 12 := .split 2 0x61306032 2 8 (-160753824860105) box12112_16_gram435 box12112_16_gram458
private theorem box12112_16_gram434_checked : box12112_16_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram433_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram434_run box12112_16_gram434_left_eq box12112_16_gram434_right_eq box12112_16_gram435_checked box12112_16_gram458_checked

def box12112_16_gram539 : Tree 12 := .split 1 0x6130 2 8 (-160753824860105) box12112_16_gram540 box12112_16_gram551
private theorem box12112_16_gram539_checked : box12112_16_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram433_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram539_run box12112_16_gram539_left_eq box12112_16_gram539_right_eq box12112_16_gram540_checked box12112_16_gram551_checked

def box12112_16_gram433 : Tree 12 := .split 0 0x0 3 6 (63678530527681) box12112_16_gram434 box12112_16_gram539
private theorem box12112_16_gram433_checked : box12112_16_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram432_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram433_run box12112_16_gram433_left_eq box12112_16_gram433_right_eq box12112_16_gram434_checked box12112_16_gram539_checked

def box12112_16_gram432 : Tree 12 := .split 1 0x3280 2 3 (77743248606387) box12112_16_gram433 box12112_16_gram578
private theorem box12112_16_gram432_checked : box12112_16_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram431_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram432_run box12112_16_gram432_left_eq box12112_16_gram432_right_eq box12112_16_gram433_checked box12112_16_gram578_checked

def box12112_16_gram602 : Tree 12 := .split 0 0x0 3 6 (63678530527681) box12112_16_gram603 box12112_16_gram644
private theorem box12112_16_gram602_checked : box12112_16_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram601_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram602_run box12112_16_gram602_left_eq box12112_16_gram602_right_eq box12112_16_gram603_checked box12112_16_gram644_checked

def box12112_16_gram601 : Tree 12 := .split 1 0x4285 2 3 (87278404321261) box12112_16_gram602 box12112_16_gram669
private theorem box12112_16_gram601_checked : box12112_16_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram431_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram601_run box12112_16_gram601_left_eq box12112_16_gram601_right_eq box12112_16_gram602_checked box12112_16_gram669_checked

def box12112_16_gram431 : Tree 12 := .split 0 0x0 2 8 (-114579561372767) box12112_16_gram432 box12112_16_gram601
private theorem box12112_16_gram431_checked : box12112_16_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram430_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram431_run box12112_16_gram431_left_eq box12112_16_gram431_right_eq box12112_16_gram432_checked box12112_16_gram601_checked

def box12112_16_gram430 : Tree 12 := .split 0 0x0 3 6 (111428383134268) box12112_16_gram431 box12112_16_gram712
private theorem box12112_16_gram430_checked : box12112_16_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram430_run box12112_16_gram430_left_eq box12112_16_gram430_right_eq box12112_16_gram431_checked box12112_16_gram712_checked

def box12112_16_gram0 : Tree 12 := .split 4 0xb387b89740316320 3 6 (15928677921095) box12112_16_gram1 box12112_16_gram430
private theorem box12112_16_gram0_checked : box12112_16_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_start = true :=
  Tree.checkToFrom_split_eq box12112_16_gram0_run box12112_16_gram0_left_eq box12112_16_gram0_right_eq box12112_16_gram1_checked box12112_16_gram430_checked

def box12112_16 : CoherenceTree 12 := .box box12112_16_gram0

theorem box12112_16_checked : box12112_16.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (206743370393976, 206928088347442) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 206928088347442)) (t := box12112_16_gram0)
    box12112_16_start_eq box12112_16_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
