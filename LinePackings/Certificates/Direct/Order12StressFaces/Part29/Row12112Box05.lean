module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram230
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram283
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram300
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram333
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram362
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram396
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram427
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram453
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.box12112_5_gram468

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_5_gram143 : Tree 12 := .split 0 0x0 2 3 (46871255693952) box12112_5_gram144 box12112_5_gram169
private theorem box12112_5_gram143_checked : box12112_5_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram143_run box12112_5_gram143_left_eq box12112_5_gram143_right_eq box12112_5_gram144_checked box12112_5_gram169_checked

def box12112_5_gram111 : Tree 12 := .split 1 0x6130 2 8 (-157744806918971) box12112_5_gram112 box12112_5_gram143
private theorem box12112_5_gram111_checked : box12112_5_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram111_run box12112_5_gram111_left_eq box12112_5_gram111_right_eq box12112_5_gram112_checked box12112_5_gram143_checked

def box12112_5_gram57 : Tree 12 := .split 1 0x6032 3 6 (-36904391749667) box12112_5_gram58 box12112_5_gram111
private theorem box12112_5_gram57_checked : box12112_5_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram57_run box12112_5_gram57_left_eq box12112_5_gram57_right_eq box12112_5_gram58_checked box12112_5_gram111_checked

def box12112_5_gram56 : Tree 12 := .split 2 0xa2853280 2 3 (77451856289956) box12112_5_gram57 box12112_5_gram188
private theorem box12112_5_gram56_checked : box12112_5_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram56_run box12112_5_gram56_left_eq box12112_5_gram56_right_eq box12112_5_gram57_checked box12112_5_gram188_checked

def box12112_5_gram190 : Tree 12 := .split 1 0x6032 3 6 (-36904391749667) box12112_5_gram191 box12112_5_gram230
private theorem box12112_5_gram190_checked : box12112_5_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram189_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram190_run box12112_5_gram190_left_eq box12112_5_gram190_right_eq box12112_5_gram191_checked box12112_5_gram230_checked

def box12112_5_gram189 : Tree 12 := .split 0 0x0 2 3 (82653872390211) box12112_5_gram190 box12112_5_gram255
private theorem box12112_5_gram189_checked : box12112_5_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram189_run box12112_5_gram189_left_eq box12112_5_gram189_right_eq box12112_5_gram190_checked box12112_5_gram255_checked

def box12112_5_gram55 : Tree 12 := .split 0 0x0 2 8 (-110593422978630) box12112_5_gram56 box12112_5_gram189
private theorem box12112_5_gram55_checked : box12112_5_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram55_run box12112_5_gram55_left_eq box12112_5_gram55_right_eq box12112_5_gram56_checked box12112_5_gram189_checked

def box12112_5_gram1 : Tree 12 := .split 0 0x0 3 6 (-85264508271462) box12112_5_gram2 box12112_5_gram55
private theorem box12112_5_gram1_checked : box12112_5_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram1_run box12112_5_gram1_left_eq box12112_5_gram1_right_eq box12112_5_gram2_checked box12112_5_gram55_checked

def box12112_5_gram282 : Tree 12 := .split 2 0x61306032 2 8 (-157744806918971) box12112_5_gram283 box12112_5_gram300
private theorem box12112_5_gram282_checked : box12112_5_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram282_run box12112_5_gram282_left_eq box12112_5_gram282_right_eq box12112_5_gram283_checked box12112_5_gram300_checked

def box12112_5_gram281 : Tree 12 := .split 0 0x0 3 6 (59815841293924) box12112_5_gram282 box12112_5_gram333
private theorem box12112_5_gram281_checked : box12112_5_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram281_run box12112_5_gram281_left_eq box12112_5_gram281_right_eq box12112_5_gram282_checked box12112_5_gram333_checked

def box12112_5_gram280 : Tree 12 := .split 0 0x0 2 3 (77451856289956) box12112_5_gram281 box12112_5_gram362
private theorem box12112_5_gram280_checked : box12112_5_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram280_run box12112_5_gram280_left_eq box12112_5_gram280_right_eq box12112_5_gram281_checked box12112_5_gram362_checked

def box12112_5_gram395 : Tree 12 := .split 1 0x4285 2 3 (82819793119444) box12112_5_gram396 box12112_5_gram427
private theorem box12112_5_gram395_checked : box12112_5_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram395_run box12112_5_gram395_left_eq box12112_5_gram395_right_eq box12112_5_gram396_checked box12112_5_gram427_checked

def box12112_5_gram279 : Tree 12 := .split 0 0x0 2 8 (-110593422978630) box12112_5_gram280 box12112_5_gram395
private theorem box12112_5_gram279_checked : box12112_5_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram279_run box12112_5_gram279_left_eq box12112_5_gram279_right_eq box12112_5_gram280_checked box12112_5_gram395_checked

def box12112_5_gram452 : Tree 12 := .split 0 0x0 2 8 (-110593422978630) box12112_5_gram453 box12112_5_gram468
private theorem box12112_5_gram452_checked : box12112_5_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram452_run box12112_5_gram452_left_eq box12112_5_gram452_right_eq box12112_5_gram453_checked box12112_5_gram468_checked

def box12112_5_gram278 : Tree 12 := .split 0 0x0 3 6 (108175957815720) box12112_5_gram279 box12112_5_gram452
private theorem box12112_5_gram278_checked : box12112_5_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram278_run box12112_5_gram278_left_eq box12112_5_gram278_right_eq box12112_5_gram279_checked box12112_5_gram452_checked

def box12112_5_gram0 : Tree 12 := .split 4 0x3210b38740316320 3 6 (11455724772129) box12112_5_gram1 box12112_5_gram278
private theorem box12112_5_gram0_checked : box12112_5_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_start = true :=
  Tree.checkToFrom_split_eq box12112_5_gram0_run box12112_5_gram0_left_eq box12112_5_gram0_right_eq box12112_5_gram1_checked box12112_5_gram278_checked

def box12112_5 : CoherenceTree 12 := .box box12112_5_gram0

theorem box12112_5_checked : box12112_5.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (204711472905845, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (204711472905845, 204896190859312)) (t := box12112_5_gram0)
    box12112_5_start_eq box12112_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
