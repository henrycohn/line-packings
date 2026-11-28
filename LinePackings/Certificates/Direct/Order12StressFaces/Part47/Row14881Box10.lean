module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.box14881_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.box14881_10_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.box14881_10_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.box14881_10_gram56

/-! # Gram checks for row 14881 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_10_gram16 : Tree 12 := .split 0 0x0 1 11 (136672638913974) box14881_10_gram17 box14881_10_gram56
private theorem box14881_10_gram16_checked : box14881_10_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram16_run box14881_10_gram16_left_eq box14881_10_gram16_right_eq box14881_10_gram17_checked box14881_10_gram56_checked

def box14881_10_gram14 : Tree 12 := .split 0 0x0 3 11 (-109250308299303) box14881_10_gram15 box14881_10_gram16
private theorem box14881_10_gram14_checked : box14881_10_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram14_run box14881_10_gram14_left_eq box14881_10_gram14_right_eq box14881_10_gram15_checked box14881_10_gram16_checked

def box14881_10_gram0 : Tree 12 := .split 13 0xb28582b5b2852130321082b5b285213032109480b097b0814081 1 11 (102103824594105) box14881_10_gram1 box14881_10_gram14
private theorem box14881_10_gram0_checked : box14881_10_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_start = true :=
  Tree.checkToFrom_split_eq box14881_10_gram0_run box14881_10_gram0_left_eq box14881_10_gram0_right_eq box14881_10_gram1_checked box14881_10_gram14_checked

def box14881_10 : CoherenceTree 12 := .box box14881_10_gram0

theorem box14881_10_checked : box14881_10.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box14881_10_gram0)
    box14881_10_start_eq box14881_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
