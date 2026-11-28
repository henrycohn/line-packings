module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.box14881_14_gram100

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_14_gram34 : Tree 12 := .split 0 0x0 1 11 (115014037267989) box14881_14_gram35 box14881_14_gram54
private theorem box14881_14_gram34_checked : box14881_14_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram34_run box14881_14_gram34_left_eq box14881_14_gram34_right_eq box14881_14_gram35_checked box14881_14_gram54_checked

def box14881_14_gram73 : Tree 12 := .split 0 0x0 1 11 (122122749332619) box14881_14_gram74 box14881_14_gram95
private theorem box14881_14_gram73_checked : box14881_14_gram73.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram73_run box14881_14_gram73_left_eq box14881_14_gram73_right_eq box14881_14_gram74_checked box14881_14_gram95_checked

def box14881_14_gram63 : Tree 12 := .split 8 0xb397b097978387b3b397978387b3b397 1 11 (115014037267989) box14881_14_gram64 box14881_14_gram73
private theorem box14881_14_gram63_checked : box14881_14_gram63.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram63_run box14881_14_gram63_left_eq box14881_14_gram63_right_eq box14881_14_gram64_checked box14881_14_gram73_checked

def box14881_14_gram33 : Tree 12 := .split 0 0x0 3 11 (-78492931115791) box14881_14_gram34 box14881_14_gram63
private theorem box14881_14_gram33_checked : box14881_14_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram33_run box14881_14_gram33_left_eq box14881_14_gram33_right_eq box14881_14_gram34_checked box14881_14_gram63_checked

def box14881_14_gram32 : Tree 12 := .split 0 0x0 1 11 (129231461397250) box14881_14_gram33 box14881_14_gram100
private theorem box14881_14_gram32_checked : box14881_14_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram32_run box14881_14_gram32_left_eq box14881_14_gram32_right_eq box14881_14_gram33_checked box14881_14_gram100_checked

def box14881_14_gram24 : Tree 12 := .split 0 0x0 3 11 (-95728907156056) box14881_14_gram25 box14881_14_gram32
private theorem box14881_14_gram24_checked : box14881_14_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram24_run box14881_14_gram24_left_eq box14881_14_gram24_right_eq box14881_14_gram25_checked box14881_14_gram32_checked

def box14881_14_gram4 : Tree 12 := .split 1 0x5183 1 11 (100796613138729) box14881_14_gram5 box14881_14_gram24
private theorem box14881_14_gram4_checked : box14881_14_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram4_run box14881_14_gram4_left_eq box14881_14_gram4_right_eq box14881_14_gram5_checked box14881_14_gram24_checked

def box14881_14_gram0 : Tree 12 := .split 16 0xb285321082b5b2852130321082b5b28582b5b285948021303210b08140814031 3 11 (-133595745351539) box14881_14_gram1 box14881_14_gram4
private theorem box14881_14_gram0_checked : box14881_14_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_start = true :=
  Tree.checkToFrom_split_eq box14881_14_gram0_run box14881_14_gram0_left_eq box14881_14_gram0_right_eq box14881_14_gram1_checked box14881_14_gram4_checked

def box14881_14 : CoherenceTree 12 := .box box14881_14_gram0

theorem box14881_14_checked : box14881_14.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box14881_14_gram0)
    box14881_14_start_eq box14881_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
