module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.box21995_8_gram188

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_8_gram30 : Tree 12 := .split 0 0x0 0 5 (185612445021838) box21995_8_gram31 box21995_8_gram50
private theorem box21995_8_gram30_checked : box21995_8_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram30_run box21995_8_gram30_left_eq box21995_8_gram30_right_eq box21995_8_gram31_checked box21995_8_gram50_checked

def box21995_8_gram78 : Tree 12 := .split 0 0x0 1 11 (103116809605574) box21995_8_gram79 box21995_8_gram90
private theorem box21995_8_gram78_checked : box21995_8_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram78_run box21995_8_gram78_left_eq box21995_8_gram78_right_eq box21995_8_gram79_checked box21995_8_gram90_checked

def box21995_8_gram101 : Tree 12 := .split 0 0x0 1 11 (103116809605574) box21995_8_gram102 box21995_8_gram117
private theorem box21995_8_gram101_checked : box21995_8_gram101.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram101_run box21995_8_gram101_left_eq box21995_8_gram101_right_eq box21995_8_gram102_checked box21995_8_gram117_checked

def box21995_8_gram77 : Tree 12 := .split 0 0x0 0 5 (185612445021838) box21995_8_gram78 box21995_8_gram101
private theorem box21995_8_gram77_checked : box21995_8_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram77_run box21995_8_gram77_left_eq box21995_8_gram77_right_eq box21995_8_gram78_checked box21995_8_gram101_checked

def box21995_8_gram29 : Tree 12 := .split 0 0x0 1 11 (91561698861648) box21995_8_gram30 box21995_8_gram77
private theorem box21995_8_gram29_checked : box21995_8_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram29_run box21995_8_gram29_left_eq box21995_8_gram29_right_eq box21995_8_gram30_checked box21995_8_gram77_checked

def box21995_8_gram27 : Tree 12 := .split 0 0x0 0 5 (164112083742768) box21995_8_gram28 box21995_8_gram29
private theorem box21995_8_gram27_checked : box21995_8_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram27_run box21995_8_gram27_left_eq box21995_8_gram27_right_eq box21995_8_gram28_checked box21995_8_gram29_checked

def box21995_8_gram1 : Tree 12 := .split 3 0x502121303210 1 11 (68451477373796) box21995_8_gram2 box21995_8_gram27
private theorem box21995_8_gram1_checked : box21995_8_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram1_run box21995_8_gram1_left_eq box21995_8_gram1_right_eq box21995_8_gram2_checked box21995_8_gram27_checked

def box21995_8_gram140 : Tree 12 := .split 0 0x0 0 5 (185612445021838) box21995_8_gram141 box21995_8_gram152
private theorem box21995_8_gram140_checked : box21995_8_gram140.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram139_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram140_run box21995_8_gram140_left_eq box21995_8_gram140_right_eq box21995_8_gram141_checked box21995_8_gram152_checked

def box21995_8_gram139 : Tree 12 := .split 0 0x0 1 11 (137782141837352) box21995_8_gram140 box21995_8_gram177
private theorem box21995_8_gram139_checked : box21995_8_gram139.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram137_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram139_run box21995_8_gram139_left_eq box21995_8_gram139_right_eq box21995_8_gram140_checked box21995_8_gram177_checked

def box21995_8_gram137 : Tree 12 := .split 0 0x0 0 5 (164112083742768) box21995_8_gram138 box21995_8_gram139
private theorem box21995_8_gram137_checked : box21995_8_gram137.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram136_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram137_run box21995_8_gram137_left_eq box21995_8_gram137_right_eq box21995_8_gram138_checked box21995_8_gram139_checked

def box21995_8_gram136 : Tree 12 := .split 3 0x502121303210 1 11 (160892363325204) box21995_8_gram137 box21995_8_gram188
private theorem box21995_8_gram136_checked : box21995_8_gram136.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram136_run box21995_8_gram136_left_eq box21995_8_gram136_right_eq box21995_8_gram137_checked box21995_8_gram188_checked

def box21995_8_gram0 : Tree 12 := .split 16 0x7185715221303210215321303210215380515021213032102153946021303210 1 11 (114671920349500) box21995_8_gram1 box21995_8_gram136
private theorem box21995_8_gram0_checked : box21995_8_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_start = true :=
  Tree.checkToFrom_split_eq box21995_8_gram0_run box21995_8_gram0_left_eq box21995_8_gram0_right_eq box21995_8_gram1_checked box21995_8_gram136_checked

def box21995_8 : CoherenceTree 12 := .box box21995_8_gram0

theorem box21995_8_checked : box21995_8.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21995_8_gram0)
    box21995_8_start_eq box21995_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
