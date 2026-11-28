module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.box22006_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.box22006_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.box22006_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.box22006_11_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.box22006_11_gram40

/-! # Gram checks for row 22006 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22006_11_gram4 : Tree 12 := .split 1 0xb397 6 11 (62068892848981) box22006_11_gram5 box22006_11_gram18
private theorem box22006_11_gram4_checked : box22006_11_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram4_run box22006_11_gram4_left_eq box22006_11_gram4_right_eq box22006_11_gram5_checked box22006_11_gram18_checked

def box22006_11_gram3 : Tree 12 := .split 0 0x0 7 11 (-71452509214338) box22006_11_gram4 box22006_11_gram39
private theorem box22006_11_gram3_checked : box22006_11_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram3_run box22006_11_gram3_left_eq box22006_11_gram3_right_eq box22006_11_gram4_checked box22006_11_gram39_checked

def box22006_11_gram2 : Tree 12 := .split 15 0x2130712032108253215321303210215321303210215321303210a8b72153 6 11 (96455493595634) box22006_11_gram3 box22006_11_gram40
private theorem box22006_11_gram2_checked : box22006_11_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram2_run box22006_11_gram2_left_eq box22006_11_gram2_right_eq box22006_11_gram3_checked box22006_11_gram40_checked

def box22006_11_gram0 : Tree 12 := .split 14 0x21303210805150212130321021303210a397b1867385718561852185 7 11 (-115222726326348) box22006_11_gram1 box22006_11_gram2
private theorem box22006_11_gram0_checked : box22006_11_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_start = true :=
  Tree.checkToFrom_split_eq box22006_11_gram0_run box22006_11_gram0_left_eq box22006_11_gram0_right_eq box22006_11_gram1_checked box22006_11_gram2_checked

def box22006_11 : CoherenceTree 12 := .box box22006_11_gram0

theorem box22006_11_checked : box22006_11.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22006_11_gram0)
    box22006_11_start_eq box22006_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
