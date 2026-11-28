module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.box30502_13_gram80

/-! # Gram checks for row 30502 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30502_13_gram26 : Tree 12 := .split 5 0x91757160762070323120 0 5 (189860125100616) box30502_13_gram27 box30502_13_gram32
private theorem box30502_13_gram26_checked : box30502_13_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram26_run box30502_13_gram26_left_eq box30502_13_gram26_right_eq box30502_13_gram27_checked box30502_13_gram32_checked

def box30502_13_gram25 : Tree 12 := .split 6 0x917571602160712060522150 2 3 (92276533657368) box30502_13_gram26 box30502_13_gram39
private theorem box30502_13_gram25_checked : box30502_13_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram25_run box30502_13_gram25_left_eq box30502_13_gram25_right_eq box30502_13_gram26_checked box30502_13_gram39_checked

def box30502_13_gram9 : Tree 12 := .split 1 0x7032 0 5 (170760264365659) box30502_13_gram10 box30502_13_gram25
private theorem box30502_13_gram9_checked : box30502_13_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram9_run box30502_13_gram9_left_eq box30502_13_gram9_right_eq box30502_13_gram10_checked box30502_13_gram25_checked

def box30502_13_gram7 : Tree 12 := .split 1 0x8520 2 3 (70745119805688) box30502_13_gram8 box30502_13_gram9
private theorem box30502_13_gram7_checked : box30502_13_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram7_run box30502_13_gram7_left_eq box30502_13_gram7_right_eq box30502_13_gram8_checked box30502_13_gram9_checked

def box30502_13_gram1 : Tree 12 := .split 0 0x0 0 5 (132560542895746) box30502_13_gram2 box30502_13_gram7
private theorem box30502_13_gram1_checked : box30502_13_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram1_run box30502_13_gram1_left_eq box30502_13_gram1_right_eq box30502_13_gram2_checked box30502_13_gram7_checked

def box30502_13_gram61 : Tree 12 := .split 4 0x8120216060522150 2 3 (135339361360728) box30502_13_gram62 box30502_13_gram75
private theorem box30502_13_gram61_checked : box30502_13_gram61.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram61_run box30502_13_gram61_left_eq box30502_13_gram61_right_eq box30502_13_gram62_checked box30502_13_gram75_checked

def box30502_13_gram57 : Tree 12 := .split 3 0x928381303120 0 5 (170760264365659) box30502_13_gram58 box30502_13_gram61
private theorem box30502_13_gram57_checked : box30502_13_gram57.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram57_run box30502_13_gram57_left_eq box30502_13_gram57_right_eq box30502_13_gram58_checked box30502_13_gram61_checked

def box30502_13_gram56 : Tree 12 := .split 1 0x2160 2 3 (156870775212408) box30502_13_gram57 box30502_13_gram80
private theorem box30502_13_gram56_checked : box30502_13_gram56.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram56_run box30502_13_gram56_left_eq box30502_13_gram56_right_eq box30502_13_gram57_checked box30502_13_gram80_checked

def box30502_13_gram54 : Tree 12 := .split 3 0xb98698322130 0 5 (132560542895746) box30502_13_gram55 box30502_13_gram56
private theorem box30502_13_gram54_checked : box30502_13_gram54.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram54_run box30502_13_gram54_left_eq box30502_13_gram54_right_eq box30502_13_gram55_checked box30502_13_gram56_checked

def box30502_13_gram0 : Tree 12 := .split 4 0xa9747692b6825061 2 3 (113807947509048) box30502_13_gram1 box30502_13_gram54
private theorem box30502_13_gram0_checked : box30502_13_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_start = true :=
  Tree.checkToFrom_split_eq box30502_13_gram0_run box30502_13_gram0_left_eq box30502_13_gram0_right_eq box30502_13_gram1_checked box30502_13_gram54_checked

def box30502_13 : CoherenceTree 12 := .box box30502_13_gram0

theorem box30502_13_checked : box30502_13.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30502_13_gram0)
    box30502_13_start_eq box30502_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
