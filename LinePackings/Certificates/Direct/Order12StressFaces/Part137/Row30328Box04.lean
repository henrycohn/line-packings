module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram153
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram196
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram233
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.box30328_4_gram250

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_4_gram1 : Tree 12 := .split 3 0xa052b0512150 0 7 (110232501414865) box30328_4_gram2 box30328_4_gram37
private theorem box30328_4_gram1_checked : box30328_4_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram1_run box30328_4_gram1_left_eq box30328_4_gram1_right_eq box30328_4_gram2_checked box30328_4_gram37_checked

def box30328_4_gram80 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (133852244287610) box30328_4_gram81 box30328_4_gram90
private theorem box30328_4_gram80_checked : box30328_4_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram80_run box30328_4_gram80_left_eq box30328_4_gram80_right_eq box30328_4_gram81_checked box30328_4_gram90_checked

def box30328_4_gram79 : Tree 12 := .split 0 0x0 5 7 (-159029961506795) box30328_4_gram80 box30328_4_gram99
private theorem box30328_4_gram79_checked : box30328_4_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram73_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram79_run box30328_4_gram79_left_eq box30328_4_gram79_right_eq box30328_4_gram80_checked box30328_4_gram99_checked

def box30328_4_gram73 : Tree 12 := .split 1 0x2150 0 7 (62993015669375) box30328_4_gram74 box30328_4_gram79
private theorem box30328_4_gram73_checked : box30328_4_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram72_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram73_run box30328_4_gram73_left_eq box30328_4_gram73_right_eq box30328_4_gram74_checked box30328_4_gram79_checked

def box30328_4_gram152 : Tree 12 := .split 0 0x0 0 5 (181091730033100) box30328_4_gram153 box30328_4_gram164
private theorem box30328_4_gram152_checked : box30328_4_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram152_run box30328_4_gram152_left_eq box30328_4_gram152_right_eq box30328_4_gram153_checked box30328_4_gram164_checked

def box30328_4_gram134 : Tree 12 := .split 1 0xa073 5 7 (-159029961506795) box30328_4_gram135 box30328_4_gram152
private theorem box30328_4_gram134_checked : box30328_4_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram134_run box30328_4_gram134_left_eq box30328_4_gram134_right_eq box30328_4_gram135_checked box30328_4_gram152_checked

def box30328_4_gram114 : Tree 12 := .split 1 0xa052 0 7 (62993015669375) box30328_4_gram115 box30328_4_gram134
private theorem box30328_4_gram114_checked : box30328_4_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram114_run box30328_4_gram114_left_eq box30328_4_gram114_right_eq box30328_4_gram115_checked box30328_4_gram134_checked

def box30328_4_gram72 : Tree 12 := .split 0 0x0 0 5 (157471987160355) box30328_4_gram73 box30328_4_gram114
private theorem box30328_4_gram72_checked : box30328_4_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram72_run box30328_4_gram72_left_eq box30328_4_gram72_right_eq box30328_4_gram73_checked box30328_4_gram114_checked

def box30328_4_gram71 : Tree 12 := .split 0 0x0 5 7 (-113348450107744) box30328_4_gram72 box30328_4_gram179
private theorem box30328_4_gram71_checked : box30328_4_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram70_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram71_run box30328_4_gram71_left_eq box30328_4_gram71_right_eq box30328_4_gram72_checked box30328_4_gram179_checked

def box30328_4_gram211 : Tree 12 := .split 0 0x0 0 5 (133852244287610) box30328_4_gram212 box30328_4_gram221
private theorem box30328_4_gram211_checked : box30328_4_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram211_run box30328_4_gram211_left_eq box30328_4_gram211_right_eq box30328_4_gram212_checked box30328_4_gram221_checked

def box30328_4_gram195 : Tree 12 := .split 1 0x8073 5 7 (-159029961506795) box30328_4_gram196 box30328_4_gram211
private theorem box30328_4_gram195_checked : box30328_4_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram194_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram195_run box30328_4_gram195_left_eq box30328_4_gram195_right_eq box30328_4_gram196_checked box30328_4_gram211_checked

def box30328_4_gram194 : Tree 12 := .split 0 0x0 0 7 (157471987160355) box30328_4_gram195 box30328_4_gram232
private theorem box30328_4_gram194_checked : box30328_4_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram193_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram194_run box30328_4_gram194_left_eq box30328_4_gram194_right_eq box30328_4_gram195_checked box30328_4_gram232_checked

def box30328_4_gram193 : Tree 12 := .split 1 0x72a5 0 5 (157471987160355) box30328_4_gram194 box30328_4_gram233
private theorem box30328_4_gram193_checked : box30328_4_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram192_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram193_run box30328_4_gram193_left_eq box30328_4_gram193_right_eq box30328_4_gram194_checked box30328_4_gram233_checked

def box30328_4_gram192 : Tree 12 := .split 2 0xa0737230 5 7 (-113348450107744) box30328_4_gram193 box30328_4_gram250
private theorem box30328_4_gram192_checked : box30328_4_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram70_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram192_run box30328_4_gram192_left_eq box30328_4_gram192_right_eq box30328_4_gram193_checked box30328_4_gram250_checked

def box30328_4_gram70 : Tree 12 := .split 1 0xa052 0 7 (110232501414865) box30328_4_gram71 box30328_4_gram192
private theorem box30328_4_gram70_checked : box30328_4_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram70_run box30328_4_gram70_left_eq box30328_4_gram70_right_eq box30328_4_gram71_checked box30328_4_gram192_checked

def box30328_4_gram0 : Tree 12 := .split 1 0x6320 0 5 (110232501414865) box30328_4_gram1 box30328_4_gram70
private theorem box30328_4_gram0_checked : box30328_4_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_start = true :=
  Tree.checkToFrom_split_eq box30328_4_gram0_run box30328_4_gram0_left_eq box30328_4_gram0_right_eq box30328_4_gram1_checked box30328_4_gram70_checked

def box30328_4 : CoherenceTree 12 := .box box30328_4_gram0

theorem box30328_4_checked : box30328_4.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (204526754952379, 204711472905845) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204711472905845)) (t := box30328_4_gram0)
    box30328_4_start_eq box30328_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
