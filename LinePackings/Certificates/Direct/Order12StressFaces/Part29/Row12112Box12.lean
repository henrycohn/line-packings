module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram165
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram190
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram236
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram239
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram291
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram328
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram331
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram369
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram393
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram412
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram443
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram476
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram514
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram563
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.box12112_12_gram592

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_12_gram131 : Tree 12 := .split 2 0x86322130 3 6 (-9700476232996) box12112_12_gram132 box12112_12_gram149
private theorem box12112_12_gram131_checked : box12112_12_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram130_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram131_run box12112_12_gram131_left_eq box12112_12_gram131_right_eq box12112_12_gram132_checked box12112_12_gram149_checked

def box12112_12_gram130 : Tree 12 := .split 0 0x0 2 3 (47772496462076) box12112_12_gram131 box12112_12_gram162
private theorem box12112_12_gram130_checked : box12112_12_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram129_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram130_run box12112_12_gram130_left_eq box12112_12_gram130_right_eq box12112_12_gram131_checked box12112_12_gram162_checked

def box12112_12_gram164 : Tree 12 := .split 1 0x2130 3 6 (-9700476232996) box12112_12_gram165 box12112_12_gram190
private theorem box12112_12_gram164_checked : box12112_12_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram163_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram164_run box12112_12_gram164_left_eq box12112_12_gram164_right_eq box12112_12_gram165_checked box12112_12_gram190_checked

def box12112_12_gram163 : Tree 12 := .split 0 0x0 2 3 (48864586992275) box12112_12_gram164 box12112_12_gram205
private theorem box12112_12_gram163_checked : box12112_12_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram129_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram163_run box12112_12_gram163_left_eq box12112_12_gram163_right_eq box12112_12_gram164_checked box12112_12_gram205_checked

def box12112_12_gram129 : Tree 12 := .split 1 0x6130 2 8 (-159657939421677) box12112_12_gram130 box12112_12_gram163
private theorem box12112_12_gram129_checked : box12112_12_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram129_run box12112_12_gram129_left_eq box12112_12_gram129_right_eq box12112_12_gram130_checked box12112_12_gram163_checked

def box12112_12_gram63 : Tree 12 := .split 1 0x6032 3 6 (-33688219873726) box12112_12_gram64 box12112_12_gram129
private theorem box12112_12_gram63_checked : box12112_12_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram63_run box12112_12_gram63_left_eq box12112_12_gram63_right_eq box12112_12_gram64_checked box12112_12_gram129_checked

def box12112_12_gram62 : Tree 12 := .split 1 0x3280 2 3 (77665065898573) box12112_12_gram63 box12112_12_gram236
private theorem box12112_12_gram62_checked : box12112_12_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram62_run box12112_12_gram62_left_eq box12112_12_gram62_right_eq box12112_12_gram63_checked box12112_12_gram236_checked

def box12112_12_gram290 : Tree 12 := .split 1 0x6130 2 8 (-66595385197878) box12112_12_gram291 box12112_12_gram328
private theorem box12112_12_gram290_checked : box12112_12_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram238_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram290_run box12112_12_gram290_left_eq box12112_12_gram290_right_eq box12112_12_gram291_checked box12112_12_gram328_checked

def box12112_12_gram238 : Tree 12 := .split 1 0x6032 3 6 (-33688219873726) box12112_12_gram239 box12112_12_gram290
private theorem box12112_12_gram238_checked : box12112_12_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram238_run box12112_12_gram238_left_eq box12112_12_gram238_right_eq box12112_12_gram239_checked box12112_12_gram290_checked

def box12112_12_gram237 : Tree 12 := .split 0 0x0 2 3 (85484385476250) box12112_12_gram238 box12112_12_gram331
private theorem box12112_12_gram237_checked : box12112_12_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram237_run box12112_12_gram237_left_eq box12112_12_gram237_right_eq box12112_12_gram238_checked box12112_12_gram331_checked

def box12112_12_gram61 : Tree 12 := .split 0 0x0 2 8 (-113126662309777) box12112_12_gram62 box12112_12_gram237
private theorem box12112_12_gram61_checked : box12112_12_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram61_run box12112_12_gram61_left_eq box12112_12_gram61_right_eq box12112_12_gram62_checked box12112_12_gram237_checked

def box12112_12_gram1 : Tree 12 := .split 0 0x0 3 6 (-81663707155186) box12112_12_gram2 box12112_12_gram61
private theorem box12112_12_gram1_checked : box12112_12_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram1_run box12112_12_gram1_left_eq box12112_12_gram1_right_eq box12112_12_gram2_checked box12112_12_gram61_checked

def box12112_12_gram392 : Tree 12 := .split 0 0x0 2 3 (48864586992275) box12112_12_gram393 box12112_12_gram412
private theorem box12112_12_gram392_checked : box12112_12_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram368_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram392_run box12112_12_gram392_left_eq box12112_12_gram392_right_eq box12112_12_gram393_checked box12112_12_gram412_checked

def box12112_12_gram368 : Tree 12 := .split 2 0x61306032 2 8 (-159657939421677) box12112_12_gram369 box12112_12_gram392
private theorem box12112_12_gram368_checked : box12112_12_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram368_run box12112_12_gram368_left_eq box12112_12_gram368_right_eq box12112_12_gram369_checked box12112_12_gram392_checked

def box12112_12_gram367 : Tree 12 := .split 0 0x0 3 6 (62262754689195) box12112_12_gram368 box12112_12_gram443
private theorem box12112_12_gram367_checked : box12112_12_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram367_run box12112_12_gram367_left_eq box12112_12_gram367_right_eq box12112_12_gram368_checked box12112_12_gram443_checked

def box12112_12_gram366 : Tree 12 := .split 2 0xa2853280 2 3 (77665065898573) box12112_12_gram367 box12112_12_gram476
private theorem box12112_12_gram366_checked : box12112_12_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram365_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram366_run box12112_12_gram366_left_eq box12112_12_gram366_right_eq box12112_12_gram367_checked box12112_12_gram476_checked

def box12112_12_gram513 : Tree 12 := .split 1 0x4285 2 3 (85651997337152) box12112_12_gram514 box12112_12_gram563
private theorem box12112_12_gram513_checked : box12112_12_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram365_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram513_run box12112_12_gram513_left_eq box12112_12_gram513_right_eq box12112_12_gram514_checked box12112_12_gram563_checked

def box12112_12_gram365 : Tree 12 := .split 0 0x0 2 8 (-113126662309777) box12112_12_gram366 box12112_12_gram513
private theorem box12112_12_gram365_checked : box12112_12_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram364_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram365_run box12112_12_gram365_left_eq box12112_12_gram365_right_eq box12112_12_gram366_checked box12112_12_gram513_checked

def box12112_12_gram364 : Tree 12 := .split 0 0x0 3 6 (110238241970655) box12112_12_gram365 box12112_12_gram592
private theorem box12112_12_gram364_checked : box12112_12_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram364_run box12112_12_gram364_left_eq box12112_12_gram364_right_eq box12112_12_gram365_checked box12112_12_gram592_checked

def box12112_12_gram0 : Tree 12 := .split 2 0xb3874031 3 6 (14287267407735) box12112_12_gram1 box12112_12_gram364
private theorem box12112_12_gram0_checked : box12112_12_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_start = true :=
  Tree.checkToFrom_split_eq box12112_12_gram0_run box12112_12_gram0_left_eq box12112_12_gram0_right_eq box12112_12_gram1_checked box12112_12_gram364_checked

def box12112_12 : CoherenceTree 12 := .box box12112_12_gram0

theorem box12112_12_checked : box12112_12.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (206004498580110, 206189216533576) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206189216533576)) (t := box12112_12_gram0)
    box12112_12_start_eq box12112_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
