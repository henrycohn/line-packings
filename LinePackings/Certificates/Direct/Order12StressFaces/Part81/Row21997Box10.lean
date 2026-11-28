module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.box21997_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.box21997_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.box21997_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.box21997_10_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.box21997_10_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.box21997_10_gram36

/-! # Gram checks for row 21997 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21997_10_gram6 : Tree 12 := .split 17 0x71902130321021b59083b253709121308410321021b5718580b3b25353b1b051b031 1 11 (123391340873368) box21997_10_gram7 box21997_10_gram8
private theorem box21997_10_gram6_checked : box21997_10_gram6.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram6_run box21997_10_gram6_left_eq box21997_10_gram6_right_eq box21997_10_gram7_checked box21997_10_gram8_checked

def box21997_10_gram5 : Tree 12 := .split 1 0x5021 1 11 (126660560554104) box21997_10_gram6 box21997_10_gram35
private theorem box21997_10_gram5_checked : box21997_10_gram5.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box21997_10_gram5_run box21997_10_gram5_left_eq box21997_10_gram5_right_eq box21997_10_gram6_checked box21997_10_gram35_checked

def box21997_10_gram3 : Tree 12 := .split 5 0x21b5b2532130321021b5 1 11 (120122121192633) box21997_10_gram4 box21997_10_gram5
private theorem box21997_10_gram3_checked : box21997_10_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram3_run box21997_10_gram3_left_eq box21997_10_gram3_right_eq box21997_10_gram4_checked box21997_10_gram5_checked

def box21997_10_gram2 : Tree 12 := .split 2 0x809191b5 1 11 (133198999915575) box21997_10_gram3 box21997_10_gram36
private theorem box21997_10_gram2_checked : box21997_10_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_10_gram2_run box21997_10_gram2_left_eq box21997_10_gram2_right_eq box21997_10_gram3_checked box21997_10_gram36_checked

def box21997_10_gram0 : Tree 12 := .split 22 0x2153b13221303210b2532153213071203210215321303210b2959283215321303210218595b385b3b0939583 1 11 (107045242469692) box21997_10_gram1 box21997_10_gram2
private theorem box21997_10_gram0_checked : box21997_10_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_start = true :=
  Tree.checkToFrom_split_eq box21997_10_gram0_run box21997_10_gram0_left_eq box21997_10_gram0_right_eq box21997_10_gram1_checked box21997_10_gram2_checked

def box21997_10 : CoherenceTree 12 := .box box21997_10_gram0

theorem box21997_10_checked : box21997_10.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21997_10_gram0)
    box21997_10_start_eq box21997_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
