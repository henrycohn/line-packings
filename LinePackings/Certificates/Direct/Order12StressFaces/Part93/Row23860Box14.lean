module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.box23860_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.box23860_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.box23860_14_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.box23860_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.box23860_14_gram50

/-! # Gram checks for row 23860 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_14_gram7 : Tree 12 := .split 0 0x0 1 11 (90676120585678) box23860_14_gram8 box23860_14_gram31
private theorem box23860_14_gram7_checked : box23860_14_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram7_run box23860_14_gram7_left_eq box23860_14_gram7_right_eq box23860_14_gram8_checked box23860_14_gram31_checked

def box23860_14_gram5 : Tree 12 := .split 3 0x4381845154b1 0 5 (165456212858516) box23860_14_gram6 box23860_14_gram7
private theorem box23860_14_gram5_checked : box23860_14_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram5_run box23860_14_gram5_left_eq box23860_14_gram5_right_eq box23860_14_gram6_checked box23860_14_gram7_checked

def box23860_14_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (67499614214712) box23860_14_gram2 box23860_14_gram5
private theorem box23860_14_gram1_checked : box23860_14_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram1_run box23860_14_gram1_left_eq box23860_14_gram1_right_eq box23860_14_gram2_checked box23860_14_gram5_checked

def box23860_14_gram0 : Tree 12 := .split 4 0x2153213032102153 1 11 (113852626956644) box23860_14_gram1 box23860_14_gram50
private theorem box23860_14_gram0_checked : box23860_14_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_start = true :=
  Tree.checkToFrom_split_eq box23860_14_gram0_run box23860_14_gram0_left_eq box23860_14_gram0_right_eq box23860_14_gram1_checked box23860_14_gram50_checked

def box23860_14 : CoherenceTree 12 := .box box23860_14_gram0

theorem box23860_14_checked : box23860_14.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (206373934487043, 206558652440509) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206558652440509)) (t := box23860_14_gram0)
    box23860_14_start_eq box23860_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
