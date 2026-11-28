module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.box23830_13_gram152

/-! # Gram checks for row 23830 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_13_gram7 : Tree 12 := .split 7 0xb720b25121303210b05121505310 1 11 (81510826731528) box23830_13_gram8 box23830_13_gram17
private theorem box23830_13_gram7_checked : box23830_13_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram7_run box23830_13_gram7_left_eq box23830_13_gram7_right_eq box23830_13_gram8_checked box23830_13_gram17_checked

def box23830_13_gram30 : Tree 12 := .split 0 0x0 1 11 (81510826731528) box23830_13_gram31 box23830_13_gram42
private theorem box23830_13_gram30_checked : box23830_13_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram30_run box23830_13_gram30_left_eq box23830_13_gram30_right_eq box23830_13_gram31_checked box23830_13_gram42_checked

def box23830_13_gram6 : Tree 12 := .split 0 0x0 0 5 (187478418084601) box23830_13_gram7 box23830_13_gram30
private theorem box23830_13_gram6_checked : box23830_13_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram6_run box23830_13_gram6_left_eq box23830_13_gram6_right_eq box23830_13_gram7_checked box23830_13_gram30_checked

def box23830_13_gram57 : Tree 12 := .split 0 0x0 0 5 (187478418084601) box23830_13_gram58 box23830_13_gram81
private theorem box23830_13_gram57_checked : box23830_13_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram57_run box23830_13_gram57_left_eq box23830_13_gram57_right_eq box23830_13_gram58_checked box23830_13_gram81_checked

def box23830_13_gram5 : Tree 12 := .split 0 0x0 1 11 (92276533657368) box23830_13_gram6 box23830_13_gram57
private theorem box23830_13_gram5_checked : box23830_13_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram5_run box23830_13_gram5_left_eq box23830_13_gram5_right_eq box23830_13_gram6_checked box23830_13_gram57_checked

def box23830_13_gram3 : Tree 12 := .split 0 0x0 0 5 (165996850333630) box23830_13_gram4 box23830_13_gram5
private theorem box23830_13_gram3_checked : box23830_13_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram3_run box23830_13_gram3_left_eq box23830_13_gram3_right_eq box23830_13_gram4_checked box23830_13_gram5_checked

def box23830_13_gram1 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (70745119805688) box23830_13_gram2 box23830_13_gram3
private theorem box23830_13_gram1_checked : box23830_13_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram1_run box23830_13_gram1_left_eq box23830_13_gram1_right_eq box23830_13_gram2_checked box23830_13_gram3_checked

def box23830_13_gram111 : Tree 12 := .split 0 0x0 1 11 (135339361360728) box23830_13_gram112 box23830_13_gram137
private theorem box23830_13_gram111_checked : box23830_13_gram111.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram109_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram111_run box23830_13_gram111_left_eq box23830_13_gram111_right_eq box23830_13_gram112_checked box23830_13_gram137_checked

def box23830_13_gram109 : Tree 12 := .split 0 0x0 0 5 (165996850333630) box23830_13_gram110 box23830_13_gram111
private theorem box23830_13_gram109_checked : box23830_13_gram109.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram108_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram109_run box23830_13_gram109_left_eq box23830_13_gram109_right_eq box23830_13_gram110_checked box23830_13_gram111_checked

def box23830_13_gram108 : Tree 12 := .split 19 0x502121303210215321303210215321303210215321303210215321303210215398b121303210 1 11 (156870775212408) box23830_13_gram109 box23830_13_gram152
private theorem box23830_13_gram108_checked : box23830_13_gram108.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram108_run box23830_13_gram108_left_eq box23830_13_gram108_right_eq box23830_13_gram109_checked box23830_13_gram152_checked

def box23830_13_gram0 : Tree 12 := .split 2 0x43906140 1 11 (113807947509048) box23830_13_gram1 box23830_13_gram108
private theorem box23830_13_gram0_checked : box23830_13_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_start = true :=
  Tree.checkToFrom_split_eq box23830_13_gram0_run box23830_13_gram0_left_eq box23830_13_gram0_right_eq box23830_13_gram1_checked box23830_13_gram108_checked

def box23830_13 : CoherenceTree 12 := .box box23830_13_gram0

theorem box23830_13_checked : box23830_13.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23830_13_gram0)
    box23830_13_start_eq box23830_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
