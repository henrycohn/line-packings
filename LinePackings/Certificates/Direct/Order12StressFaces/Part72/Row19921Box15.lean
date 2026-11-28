module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.box19921_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.box19921_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.box19921_15_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.box19921_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.box19921_15_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.box19921_15_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.box19921_15_gram106

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19921_15_gram19 : Tree 12 := .split 2 0x70b8b051 3 11 (-98569278431198) box19921_15_gram20 box19921_15_gram43
private theorem box19921_15_gram19_checked : box19921_15_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram19_run box19921_15_gram19_left_eq box19921_15_gram19_right_eq box19921_15_gram20_checked box19921_15_gram43_checked

def box19921_15_gram18 : Tree 12 := .split 0 0x0 1 11 (104660670382450) box19921_15_gram19 box19921_15_gram68
private theorem box19921_15_gram18_checked : box19921_15_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram18_run box19921_15_gram18_left_eq box19921_15_gram18_right_eq box19921_15_gram19_checked box19921_15_gram68_checked

def box19921_15_gram4 : Tree 12 := .split 10 0x63a8b3a787b3a5b3a3b7b3a7a3b7b3a772a3a3b7 1 11 (93977199178329) box19921_15_gram5 box19921_15_gram18
private theorem box19921_15_gram4_checked : box19921_15_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram4_run box19921_15_gram4_left_eq box19921_15_gram4_right_eq box19921_15_gram5_checked box19921_15_gram18_checked

def box19921_15_gram3 : Tree 12 := .split 0 0x0 3 11 (-89383561642011) box19921_15_gram4 box19921_15_gram81
private theorem box19921_15_gram3_checked : box19921_15_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram3_run box19921_15_gram3_left_eq box19921_15_gram3_right_eq box19921_15_gram4_checked box19921_15_gram81_checked

def box19921_15_gram1 : Tree 12 := .split 25 0x50212130321021536152a53242512130321021532130321021532130321021532130321021532130321061b5215321303210 1 11 (72610256770087) box19921_15_gram2 box19921_15_gram3
private theorem box19921_15_gram1_checked : box19921_15_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram1_run box19921_15_gram1_left_eq box19921_15_gram1_right_eq box19921_15_gram2_checked box19921_15_gram3_checked

def box19921_15_gram0 : Tree 12 := .split 9 0x63b8b3a7a3b7b3a7b265b3a8a3b765b25471 1 11 (115344141586572) box19921_15_gram1 box19921_15_gram106
private theorem box19921_15_gram0_checked : box19921_15_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_start = true :=
  Tree.checkToFrom_split_eq box19921_15_gram0_run box19921_15_gram0_left_eq box19921_15_gram0_right_eq box19921_15_gram1_checked box19921_15_gram106_checked

def box19921_15 : CoherenceTree 12 := .box box19921_15_gram0

theorem box19921_15_checked : box19921_15.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box19921_15_gram0)
    box19921_15_start_eq box19921_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
