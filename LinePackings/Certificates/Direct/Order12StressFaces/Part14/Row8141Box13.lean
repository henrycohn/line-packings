module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.box8141_13_gram130

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8141_13_gram28 : Tree 12 := .split 5 0x32108041437190717031 1 9 (103744764544476) box8141_13_gram29 box8141_13_gram32
private theorem box8141_13_gram28_checked : box8141_13_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram28_run box8141_13_gram28_left_eq box8141_13_gram28_right_eq box8141_13_gram29_checked box8141_13_gram32_checked

def box8141_13_gram27 : Tree 12 := .split 3 0xb198b1945194 1 7 (107247178699424) box8141_13_gram28 box8141_13_gram51
private theorem box8141_13_gram27_checked : box8141_13_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram27_run box8141_13_gram27_left_eq box8141_13_gram27_right_eq box8141_13_gram28_checked box8141_13_gram51_checked

def box8141_13_gram25 : Tree 12 := .split 8 0x96b776b996b776b996b776b996b78174 1 9 (83946102410897) box8141_13_gram26 box8141_13_gram27
private theorem box8141_13_gram25_checked : box8141_13_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram25_run box8141_13_gram25_left_eq box8141_13_gram25_right_eq box8141_13_gram26_checked box8141_13_gram27_checked

def box8141_13_gram1 : Tree 12 := .split 12 0x76b996b776b996b776b996b776b996b776b996b776b98194 1 7 (82138144406005) box8141_13_gram2 box8141_13_gram25
private theorem box8141_13_gram1_checked : box8141_13_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram1_run box8141_13_gram1_left_eq box8141_13_gram1_right_eq box8141_13_gram2_checked box8141_13_gram25_checked

def box8141_13_gram55 : Tree 12 := .split 0 0x0 1 9 (143342088811634) box8141_13_gram56 box8141_13_gram63
private theorem box8141_13_gram55_checked : box8141_13_gram55.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram55_run box8141_13_gram55_left_eq box8141_13_gram55_right_eq box8141_13_gram56_checked box8141_13_gram63_checked

def box8141_13_gram83 : Tree 12 := .split 1 0xb194 1 7 (63542592969330) box8141_13_gram84 box8141_13_gram99
private theorem box8141_13_gram83_checked : box8141_13_gram83.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram83_run box8141_13_gram83_left_eq box8141_13_gram83_right_eq box8141_13_gram84_checked box8141_13_gram99_checked

def box8141_13_gram82 : Tree 12 := .split 8 0xb2a5a28582b6b2767240b19740717031 1 9 (143342088811634) box8141_13_gram83 box8141_13_gram114
private theorem box8141_13_gram82_checked : box8141_13_gram82.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram82_run box8141_13_gram82_left_eq box8141_13_gram82_right_eq box8141_13_gram83_checked box8141_13_gram114_checked

def box8141_13_gram54 : Tree 12 := .split 1 0x5194 1 7 (51589159346996) box8141_13_gram55 box8141_13_gram82
private theorem box8141_13_gram54_checked : box8141_13_gram54.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram54_run box8141_13_gram54_left_eq box8141_13_gram54_right_eq box8141_13_gram55_checked box8141_13_gram82_checked

def box8141_13_gram53 : Tree 12 := .split 2 0x76b93210 1 9 (163140750945213) box8141_13_gram54 box8141_13_gram121
private theorem box8141_13_gram53_checked : box8141_13_gram53.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram53_run box8141_13_gram53_left_eq box8141_13_gram53_right_eq box8141_13_gram54_checked box8141_13_gram121_checked

def box8141_13_gram52 : Tree 12 := .split 0 0x0 1 7 (75496026591664) box8141_13_gram53 box8141_13_gram130
private theorem box8141_13_gram52_checked : box8141_13_gram52.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram52_run box8141_13_gram52_left_eq box8141_13_gram52_right_eq box8141_13_gram53_checked box8141_13_gram130_checked

def box8141_13_gram0 : Tree 12 := .split 12 0x4021214085ba87b985b9b498729496748374a17491429042 1 9 (123543426678055) box8141_13_gram1 box8141_13_gram52
private theorem box8141_13_gram0_checked : box8141_13_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_start = true :=
  Tree.checkToFrom_split_eq box8141_13_gram0_run box8141_13_gram0_left_eq box8141_13_gram0_right_eq box8141_13_gram1_checked box8141_13_gram52_checked

def box8141_13 : CoherenceTree 12 := .box box8141_13_gram0

theorem box8141_13_checked : box8141_13.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box8141_13_gram0)
    box8141_13_start_eq box8141_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
