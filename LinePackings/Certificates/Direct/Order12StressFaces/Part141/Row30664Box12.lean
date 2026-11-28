module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.box30664_12_gram72

/-! # Gram checks for row 30664 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30664_12_gram5 : Tree 12 := .split 1 0x97b6 6 7 (97309804089540) box30664_12_gram6 box30664_12_gram27
private theorem box30664_12_gram5_checked : box30664_12_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram5_run box30664_12_gram5_left_eq box30664_12_gram5_right_eq box30664_12_gram6_checked box30664_12_gram27_checked

def box30664_12_gram4 : Tree 12 := .split 1 0xb276 9 11 (-170316906577340) box30664_12_gram5 box30664_12_gram42
private theorem box30664_12_gram4_checked : box30664_12_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram4_run box30664_12_gram4_left_eq box30664_12_gram4_right_eq box30664_12_gram5_checked box30664_12_gram42_checked

def box30664_12_gram2 : Tree 12 := .split 0 0x0 6 7 (74831993377561) box30664_12_gram3 box30664_12_gram4
private theorem box30664_12_gram2_checked : box30664_12_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram2_run box30664_12_gram2_left_eq box30664_12_gram2_right_eq box30664_12_gram3_checked box30664_12_gram4_checked

def box30664_12_gram1 : Tree 12 := .split 0 0x0 9 11 (-130934955505240) box30664_12_gram2 box30664_12_gram51
private theorem box30664_12_gram1_checked : box30664_12_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram1_run box30664_12_gram1_left_eq box30664_12_gram1_right_eq box30664_12_gram2_checked box30664_12_gram51_checked

def box30664_12_gram55 : Tree 12 := .split 7 0xb07264b7b4737092a6b997b6b596 6 7 (142265425513499) box30664_12_gram56 box30664_12_gram63
private theorem box30664_12_gram55_checked : box30664_12_gram55.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram55_run box30664_12_gram55_left_eq box30664_12_gram55_right_eq box30664_12_gram56_checked box30664_12_gram63_checked

def box30664_12_gram54 : Tree 12 := .split 2 0x73b6b276 9 11 (-170316906577340) box30664_12_gram55 box30664_12_gram68
private theorem box30664_12_gram54_checked : box30664_12_gram54.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram54_run box30664_12_gram54_left_eq box30664_12_gram54_right_eq box30664_12_gram55_checked box30664_12_gram68_checked

def box30664_12_gram53 : Tree 12 := .split 0 0x0 6 7 (164743236225479) box30664_12_gram54 box30664_12_gram71
private theorem box30664_12_gram53_checked : box30664_12_gram53.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram53_run box30664_12_gram53_left_eq box30664_12_gram53_right_eq box30664_12_gram54_checked box30664_12_gram71_checked

def box30664_12_gram52 : Tree 12 := .split 1 0x73b6 9 11 (-130934955505240) box30664_12_gram53 box30664_12_gram72
private theorem box30664_12_gram52_checked : box30664_12_gram52.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram52_run box30664_12_gram52_left_eq box30664_12_gram52_right_eq box30664_12_gram53_checked box30664_12_gram72_checked

def box30664_12_gram0 : Tree 12 := .split 4 0x7042a6b853a8b963 6 7 (119787614801520) box30664_12_gram1 box30664_12_gram52
private theorem box30664_12_gram0_checked : box30664_12_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_start = true :=
  Tree.checkToFrom_split_eq box30664_12_gram0_run box30664_12_gram0_left_eq box30664_12_gram0_right_eq box30664_12_gram1_checked box30664_12_gram52_checked

def box30664_12 : CoherenceTree 12 := .box box30664_12_gram0

theorem box30664_12_checked : box30664_12.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30664_12_gram0)
    box30664_12_start_eq box30664_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
