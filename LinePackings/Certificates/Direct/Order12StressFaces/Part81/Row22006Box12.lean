module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.box22006_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.box22006_12_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.box22006_12_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.box22006_12_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.box22006_12_gram44

/-! # Gram checks for row 22006 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22006_12_gram4 : Tree 12 := .split 2 0x73b8b397 6 11 (62301049663310) box22006_12_gram5 box22006_12_gram22
private theorem box22006_12_gram4_checked : box22006_12_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram4_run box22006_12_gram4_left_eq box22006_12_gram4_right_eq box22006_12_gram5_checked box22006_12_gram22_checked

def box22006_12_gram3 : Tree 12 := .split 0 0x0 7 11 (-71794378605327) box22006_12_gram4 box22006_12_gram43
private theorem box22006_12_gram3_checked : box22006_12_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram3_run box22006_12_gram3_left_eq box22006_12_gram3_right_eq box22006_12_gram4_checked box22006_12_gram43_checked

def box22006_12_gram2 : Tree 12 := .split 16 0x2130321082532153213032102153213032102153213032102130321021533210 6 11 (95823737067911) box22006_12_gram3 box22006_12_gram44
private theorem box22006_12_gram2_checked : box22006_12_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram2_run box22006_12_gram2_left_eq box22006_12_gram2_right_eq box22006_12_gram3_checked box22006_12_gram44_checked

def box22006_12_gram0 : Tree 12 := .split 16 0x213032102153b7628051502121303210a3977385b28561852185658121303210 7 11 (-114810394951943) box22006_12_gram1 box22006_12_gram2
private theorem box22006_12_gram0_checked : box22006_12_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_start = true :=
  Tree.checkToFrom_split_eq box22006_12_gram0_run box22006_12_gram0_left_eq box22006_12_gram0_right_eq box22006_12_gram1_checked box22006_12_gram2_checked

def box22006_12 : CoherenceTree 12 := .box box22006_12_gram0

theorem box22006_12_checked : box22006_12.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22006_12_gram0)
    box22006_12_start_eq box22006_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
