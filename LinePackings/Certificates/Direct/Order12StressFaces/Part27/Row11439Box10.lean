module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.box11439_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.box11439_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.box11439_10_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.box11439_10_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.box11439_10_gram68

/-! # Gram checks for row 11439 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_10_gram4 : Tree 12 := .split 0 0x0 3 5 (-70267208676881) box11439_10_gram5 box11439_10_gram28
private theorem box11439_10_gram4_checked : box11439_10_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram4_run box11439_10_gram4_left_eq box11439_10_gram4_right_eq box11439_10_gram5_checked box11439_10_gram28_checked

def box11439_10_gram3 : Tree 12 := .split 0 0x0 0 5 (113523452323222) box11439_10_gram4 box11439_10_gram49
private theorem box11439_10_gram3_checked : box11439_10_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram3_run box11439_10_gram3_left_eq box11439_10_gram3_right_eq box11439_10_gram4_checked box11439_10_gram49_checked

def box11439_10_gram2 : Tree 12 := .split 0 0x0 3 10 (-116128698489512) box11439_10_gram3 box11439_10_gram68
private theorem box11439_10_gram2_checked : box11439_10_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram2_run box11439_10_gram2_left_eq box11439_10_gram2_right_eq box11439_10_gram3_checked box11439_10_gram68_checked

def box11439_10_gram0 : Tree 12 := .split 5 0x42536372403121303210 3 5 (-116128698489512) box11439_10_gram1 box11439_10_gram2
private theorem box11439_10_gram0_checked : box11439_10_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_start = true :=
  Tree.checkToFrom_split_eq box11439_10_gram0_run box11439_10_gram0_left_eq box11439_10_gram0_right_eq box11439_10_gram1_checked box11439_10_gram2_checked

def box11439_10 : CoherenceTree 12 := .box box11439_10_gram0

theorem box11439_10_checked : box11439_10.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11439_10_gram0)
    box11439_10_start_eq box11439_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
