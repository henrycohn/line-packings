module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram175
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram203
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram240
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram262
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.box30328_6_gram280

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_6_gram1 : Tree 12 := .split 2 0xa052b051 0 7 (110954586984710) box30328_6_gram2 box30328_6_gram39
private theorem box30328_6_gram1_checked : box30328_6_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram1_run box30328_6_gram1_left_eq box30328_6_gram1_right_eq box30328_6_gram2_checked box30328_6_gram39_checked

def box30328_6_gram88 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (134486167441727) box30328_6_gram89 box30328_6_gram100
private theorem box30328_6_gram88_checked : box30328_6_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram88_run box30328_6_gram88_left_eq box30328_6_gram88_right_eq box30328_6_gram89_checked box30328_6_gram100_checked

def box30328_6_gram87 : Tree 12 := .split 0 0x0 5 7 (-159776755304081) box30328_6_gram88 box30328_6_gram113
private theorem box30328_6_gram87_checked : box30328_6_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram87_run box30328_6_gram87_left_eq box30328_6_gram87_right_eq box30328_6_gram88_checked box30328_6_gram113_checked

def box30328_6_gram81 : Tree 12 := .split 1 0x2150 0 7 (63891426070676) box30328_6_gram82 box30328_6_gram87
private theorem box30328_6_gram81_checked : box30328_6_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram81_run box30328_6_gram81_left_eq box30328_6_gram81_right_eq box30328_6_gram82_checked box30328_6_gram87_checked

def box30328_6_gram174 : Tree 12 := .split 0 0x0 0 5 (181549328355761) box30328_6_gram175 box30328_6_gram188
private theorem box30328_6_gram174_checked : box30328_6_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram154_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram174_run box30328_6_gram174_left_eq box30328_6_gram174_right_eq box30328_6_gram175_checked box30328_6_gram188_checked

def box30328_6_gram154 : Tree 12 := .split 1 0xa073 5 7 (-159776755304081) box30328_6_gram155 box30328_6_gram174
private theorem box30328_6_gram154_checked : box30328_6_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram132_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram154_run box30328_6_gram154_left_eq box30328_6_gram154_right_eq box30328_6_gram155_checked box30328_6_gram174_checked

def box30328_6_gram132 : Tree 12 := .split 0 0x0 0 7 (63891426070676) box30328_6_gram133 box30328_6_gram154
private theorem box30328_6_gram132_checked : box30328_6_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram132_run box30328_6_gram132_left_eq box30328_6_gram132_right_eq box30328_6_gram133_checked box30328_6_gram154_checked

def box30328_6_gram80 : Tree 12 := .split 0 0x0 0 5 (158017747898744) box30328_6_gram81 box30328_6_gram132
private theorem box30328_6_gram80_checked : box30328_6_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram80_run box30328_6_gram80_left_eq box30328_6_gram80_right_eq box30328_6_gram81_checked box30328_6_gram132_checked

def box30328_6_gram79 : Tree 12 := .split 0 0x0 5 7 (-114472601795383) box30328_6_gram80 box30328_6_gram203
private theorem box30328_6_gram79_checked : box30328_6_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram79_run box30328_6_gram79_left_eq box30328_6_gram79_right_eq box30328_6_gram80_checked box30328_6_gram203_checked

def box30328_6_gram239 : Tree 12 := .split 0 0x0 0 5 (134486167441727) box30328_6_gram240 box30328_6_gram251
private theorem box30328_6_gram239_checked : box30328_6_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram223_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram239_run box30328_6_gram239_left_eq box30328_6_gram239_right_eq box30328_6_gram240_checked box30328_6_gram251_checked

def box30328_6_gram223 : Tree 12 := .split 1 0x8073 5 7 (-159776755304081) box30328_6_gram224 box30328_6_gram239
private theorem box30328_6_gram223_checked : box30328_6_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram223_run box30328_6_gram223_left_eq box30328_6_gram223_right_eq box30328_6_gram224_checked box30328_6_gram239_checked

def box30328_6_gram222 : Tree 12 := .split 0 0x0 0 7 (158017747898744) box30328_6_gram223 box30328_6_gram262
private theorem box30328_6_gram222_checked : box30328_6_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram222_run box30328_6_gram222_left_eq box30328_6_gram222_right_eq box30328_6_gram223_checked box30328_6_gram262_checked

def box30328_6_gram221 : Tree 12 := .split 1 0x72a5 0 5 (158017747898744) box30328_6_gram222 box30328_6_gram263
private theorem box30328_6_gram221_checked : box30328_6_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram220_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram221_run box30328_6_gram221_left_eq box30328_6_gram221_right_eq box30328_6_gram222_checked box30328_6_gram263_checked

def box30328_6_gram220 : Tree 12 := .split 2 0xa0737230 5 7 (-114472601795383) box30328_6_gram221 box30328_6_gram280
private theorem box30328_6_gram220_checked : box30328_6_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram78_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram220_run box30328_6_gram220_left_eq box30328_6_gram220_right_eq box30328_6_gram221_checked box30328_6_gram280_checked

def box30328_6_gram78 : Tree 12 := .split 0 0x0 0 7 (110954586984710) box30328_6_gram79 box30328_6_gram220
private theorem box30328_6_gram78_checked : box30328_6_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram78_run box30328_6_gram78_left_eq box30328_6_gram78_right_eq box30328_6_gram79_checked box30328_6_gram220_checked

def box30328_6_gram0 : Tree 12 := .split 0 0x0 0 5 (110954586984710) box30328_6_gram1 box30328_6_gram78
private theorem box30328_6_gram0_checked : box30328_6_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_start = true :=
  Tree.checkToFrom_split_eq box30328_6_gram0_run box30328_6_gram0_left_eq box30328_6_gram0_right_eq box30328_6_gram1_checked box30328_6_gram78_checked

def box30328_6 : CoherenceTree 12 := .box box30328_6_gram0

theorem box30328_6_checked : box30328_6.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (204896190859312, 205080908812778) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205080908812778)) (t := box30328_6_gram0)
    box30328_6_start_eq box30328_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
