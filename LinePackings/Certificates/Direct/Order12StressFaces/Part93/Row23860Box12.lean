module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.box23860_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.box23860_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.box23860_12_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.box23860_12_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.box23860_12_gram46

/-! # Gram checks for row 23860 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_12_gram7 : Tree 12 := .split 0 0x0 1 11 (89861023753827) box23860_12_gram8 box23860_12_gram27
private theorem box23860_12_gram7_checked : box23860_12_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram7_run box23860_12_gram7_left_eq box23860_12_gram7_right_eq box23860_12_gram8_checked box23860_12_gram27_checked

def box23860_12_gram5 : Tree 12 := .split 3 0x4381845154b1 0 5 (165042088305376) box23860_12_gram6 box23860_12_gram7
private theorem box23860_12_gram5_checked : box23860_12_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram5_run box23860_12_gram5_left_eq box23860_12_gram5_right_eq box23860_12_gram6_checked box23860_12_gram7_checked

def box23860_12_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (66595385197877) box23860_12_gram2 box23860_12_gram5
private theorem box23860_12_gram1_checked : box23860_12_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram1_run box23860_12_gram1_left_eq box23860_12_gram1_right_eq box23860_12_gram2_checked box23860_12_gram5_checked

def box23860_12_gram0 : Tree 12 := .split 6 0x215321303210215321303210 1 11 (113126662309777) box23860_12_gram1 box23860_12_gram46
private theorem box23860_12_gram0_checked : box23860_12_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_start = true :=
  Tree.checkToFrom_split_eq box23860_12_gram0_run box23860_12_gram0_left_eq box23860_12_gram0_right_eq box23860_12_gram1_checked box23860_12_gram46_checked

def box23860_12 : CoherenceTree 12 := .box box23860_12_gram0

theorem box23860_12_checked : box23860_12.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (206004498580110, 206189216533576) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206189216533576)) (t := box23860_12_gram0)
    box23860_12_start_eq box23860_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
