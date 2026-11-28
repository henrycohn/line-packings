module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram239
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram280
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram285
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram306
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram345
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram354
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram362
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram393
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram418
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram421
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram459
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram485
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram529
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram552
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram576
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram587
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram614
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram641
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram682
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram707
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.box12112_17_gram754

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_17_gram72 : Tree 12 := .split 0 0x0 2 8 (-161028099272604) box12112_17_gram73 box12112_17_gram88
private theorem box12112_17_gram72_checked : box12112_17_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram71_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram72_run box12112_17_gram72_left_eq box12112_17_gram72_right_eq box12112_17_gram73_checked box12112_17_gram88_checked

def box12112_17_gram182 : Tree 12 := .split 1 0x2130 3 6 (-7504690975634) box12112_17_gram183 box12112_17_gram216
private theorem box12112_17_gram182_checked : box12112_17_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram181_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram182_run box12112_17_gram182_left_eq box12112_17_gram182_right_eq box12112_17_gram183_checked box12112_17_gram216_checked

def box12112_17_gram181 : Tree 12 := .split 0 0x0 2 3 (50265621013678) box12112_17_gram182 box12112_17_gram239
private theorem box12112_17_gram181_checked : box12112_17_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram147_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram181_run box12112_17_gram181_left_eq box12112_17_gram181_right_eq box12112_17_gram182_checked box12112_17_gram239_checked

def box12112_17_gram147 : Tree 12 := .split 1 0x6130 2 8 (-161028099272604) box12112_17_gram148 box12112_17_gram181
private theorem box12112_17_gram147_checked : box12112_17_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram147_run box12112_17_gram147_left_eq box12112_17_gram147_right_eq box12112_17_gram148_checked box12112_17_gram181_checked

def box12112_17_gram71 : Tree 12 := .split 1 0x6032 3 6 (-31351079561916) box12112_17_gram72 box12112_17_gram147
private theorem box12112_17_gram71_checked : box12112_17_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram71_run box12112_17_gram71_left_eq box12112_17_gram71_right_eq box12112_17_gram72_checked box12112_17_gram147_checked

def box12112_17_gram70 : Tree 12 := .split 1 0x3280 2 3 (77757263839666) box12112_17_gram71 box12112_17_gram280
private theorem box12112_17_gram70_checked : box12112_17_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram69_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram70_run box12112_17_gram70_left_eq box12112_17_gram70_right_eq box12112_17_gram71_checked box12112_17_gram280_checked

def box12112_17_gram284 : Tree 12 := .split 0 0x0 2 3 (55145534304609) box12112_17_gram285 box12112_17_gram306
private theorem box12112_17_gram284_checked : box12112_17_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram283_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram284_run box12112_17_gram284_left_eq box12112_17_gram284_right_eq box12112_17_gram285_checked box12112_17_gram306_checked

def box12112_17_gram283 : Tree 12 := .split 2 0xb2637263 2 8 (-68858685215995) box12112_17_gram284 box12112_17_gram345
private theorem box12112_17_gram283_checked : box12112_17_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram282_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram283_run box12112_17_gram283_left_eq box12112_17_gram283_right_eq box12112_17_gram284_checked box12112_17_gram345_checked

def box12112_17_gram361 : Tree 12 := .split 2 0x61306032 3 6 (-7504690975634) box12112_17_gram362 box12112_17_gram393
private theorem box12112_17_gram361_checked : box12112_17_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram361_run box12112_17_gram361_left_eq box12112_17_gram361_right_eq box12112_17_gram362_checked box12112_17_gram393_checked

def box12112_17_gram353 : Tree 12 := .split 0 0x0 2 3 (55145534304609) box12112_17_gram354 box12112_17_gram361
private theorem box12112_17_gram353_checked : box12112_17_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram353_run box12112_17_gram353_left_eq box12112_17_gram353_right_eq box12112_17_gram354_checked box12112_17_gram361_checked

def box12112_17_gram352 : Tree 12 := .split 1 0x6130 2 8 (-68858685215995) box12112_17_gram353 box12112_17_gram418
private theorem box12112_17_gram352_checked : box12112_17_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram282_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram352_run box12112_17_gram352_left_eq box12112_17_gram352_right_eq box12112_17_gram353_checked box12112_17_gram418_checked

def box12112_17_gram282 : Tree 12 := .split 1 0x6032 3 6 (-31351079561916) box12112_17_gram283 box12112_17_gram352
private theorem box12112_17_gram282_checked : box12112_17_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram282_run box12112_17_gram282_left_eq box12112_17_gram282_right_eq box12112_17_gram283_checked box12112_17_gram352_checked

def box12112_17_gram281 : Tree 12 := .split 0 0x0 2 3 (87517090421528) box12112_17_gram282 box12112_17_gram421
private theorem box12112_17_gram281_checked : box12112_17_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram281_run box12112_17_gram281_left_eq box12112_17_gram281_right_eq box12112_17_gram282_checked box12112_17_gram421_checked

def box12112_17_gram69 : Tree 12 := .split 0 0x0 2 8 (-114943392244299) box12112_17_gram70 box12112_17_gram281
private theorem box12112_17_gram69_checked : box12112_17_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram69_run box12112_17_gram69_left_eq box12112_17_gram69_right_eq box12112_17_gram70_checked box12112_17_gram281_checked

def box12112_17_gram1 : Tree 12 := .split 0 0x0 3 6 (-79043856734480) box12112_17_gram2 box12112_17_gram69
private theorem box12112_17_gram1_checked : box12112_17_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram1_run box12112_17_gram1_left_eq box12112_17_gram1_right_eq box12112_17_gram2_checked box12112_17_gram69_checked

def box12112_17_gram528 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (40188086196931) box12112_17_gram529 box12112_17_gram552
private theorem box12112_17_gram528_checked : box12112_17_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram484_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram528_run box12112_17_gram528_left_eq box12112_17_gram528_right_eq box12112_17_gram529_checked box12112_17_gram552_checked

def box12112_17_gram484 : Tree 12 := .split 0 0x0 2 3 (50265621013678) box12112_17_gram485 box12112_17_gram528
private theorem box12112_17_gram484_checked : box12112_17_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram458_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram484_run box12112_17_gram484_left_eq box12112_17_gram484_right_eq box12112_17_gram485_checked box12112_17_gram528_checked

def box12112_17_gram458 : Tree 12 := .split 2 0x61306032 2 8 (-161028099272604) box12112_17_gram459 box12112_17_gram484
private theorem box12112_17_gram458_checked : box12112_17_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram457_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram458_run box12112_17_gram458_left_eq box12112_17_gram458_right_eq box12112_17_gram459_checked box12112_17_gram484_checked

def box12112_17_gram575 : Tree 12 := .split 1 0x6130 2 8 (-161028099272604) box12112_17_gram576 box12112_17_gram587
private theorem box12112_17_gram575_checked : box12112_17_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram457_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram575_run box12112_17_gram575_left_eq box12112_17_gram575_right_eq box12112_17_gram576_checked box12112_17_gram587_checked

def box12112_17_gram457 : Tree 12 := .split 0 0x0 3 6 (64034474783213) box12112_17_gram458 box12112_17_gram575
private theorem box12112_17_gram457_checked : box12112_17_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram456_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram457_run box12112_17_gram457_left_eq box12112_17_gram457_right_eq box12112_17_gram458_checked box12112_17_gram575_checked

def box12112_17_gram456 : Tree 12 := .split 1 0x3280 2 3 (77757263839666) box12112_17_gram457 box12112_17_gram614
private theorem box12112_17_gram456_checked : box12112_17_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram456_run box12112_17_gram456_left_eq box12112_17_gram456_right_eq box12112_17_gram457_checked box12112_17_gram614_checked

def box12112_17_gram640 : Tree 12 := .split 0 0x0 3 6 (64034474783213) box12112_17_gram641 box12112_17_gram682
private theorem box12112_17_gram640_checked : box12112_17_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram639_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram640_run box12112_17_gram640_left_eq box12112_17_gram640_right_eq box12112_17_gram641_checked box12112_17_gram682_checked

def box12112_17_gram639 : Tree 12 := .split 1 0x4285 2 3 (87685915679608) box12112_17_gram640 box12112_17_gram707
private theorem box12112_17_gram639_checked : box12112_17_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram639_run box12112_17_gram639_left_eq box12112_17_gram639_right_eq box12112_17_gram640_checked box12112_17_gram707_checked

def box12112_17_gram455 : Tree 12 := .split 0 0x0 2 8 (-114943392244299) box12112_17_gram456 box12112_17_gram639
private theorem box12112_17_gram455_checked : box12112_17_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram455_run box12112_17_gram455_left_eq box12112_17_gram455_right_eq box12112_17_gram456_checked box12112_17_gram639_checked

def box12112_17_gram454 : Tree 12 := .split 0 0x0 3 6 (111727251955778) box12112_17_gram455 box12112_17_gram754
private theorem box12112_17_gram454_checked : box12112_17_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram454_run box12112_17_gram454_left_eq box12112_17_gram454_right_eq box12112_17_gram455_checked box12112_17_gram754_checked

def box12112_17_gram0 : Tree 12 := .split 3 0xb38740316320 3 6 (16341697610649) box12112_17_gram1 box12112_17_gram454
private theorem box12112_17_gram0_checked : box12112_17_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_start = true :=
  Tree.checkToFrom_split_eq box12112_17_gram0_run box12112_17_gram0_left_eq box12112_17_gram0_right_eq box12112_17_gram1_checked box12112_17_gram454_checked

def box12112_17 : CoherenceTree 12 := .box box12112_17_gram0

theorem box12112_17_checked : box12112_17.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (206928088347442, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (206928088347442, 207112806300908)) (t := box12112_17_gram0)
    box12112_17_start_eq box12112_17_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
