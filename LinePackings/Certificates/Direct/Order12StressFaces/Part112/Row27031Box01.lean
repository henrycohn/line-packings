module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.box27031_1_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.box27031_1_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.box27031_1_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.box27031_1_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.box27031_1_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.box27031_1_gram336

/-! # Gram checks for row 27031 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_1_gram2 : Tree 12 := .split 0 0x0 0 7 (109603744591009) box27031_1_gram3 box27031_1_gram72
private theorem box27031_1_gram2_checked : box27031_1_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram2_run box27031_1_gram2_left_eq box27031_1_gram2_right_eq box27031_1_gram3_checked box27031_1_gram72_checked

def box27031_1_gram223 : Tree 12 := .split 1 0x7320 4 7 (-109603744591010) box27031_1_gram224 box27031_1_gram295
private theorem box27031_1_gram223_checked : box27031_1_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram131_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram223_run box27031_1_gram223_left_eq box27031_1_gram223_right_eq box27031_1_gram224_checked box27031_1_gram295_checked

def box27031_1_gram131 : Tree 12 := .split 0 0x0 0 7 (109603744591009) box27031_1_gram132 box27031_1_gram223
private theorem box27031_1_gram131_checked : box27031_1_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram131_run box27031_1_gram131_left_eq box27031_1_gram131_right_eq box27031_1_gram132_checked box27031_1_gram223_checked

def box27031_1_gram1 : Tree 12 := .split 0 0x0 0 10 (-108948214417768) box27031_1_gram2 box27031_1_gram131
private theorem box27031_1_gram1_checked : box27031_1_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram1_run box27031_1_gram1_left_eq box27031_1_gram1_right_eq box27031_1_gram2_checked box27031_1_gram131_checked

def box27031_1_gram0 : Tree 12 := .split 6 0x423021303210213032102130 0 10 (-13369673883156) box27031_1_gram1 box27031_1_gram336
private theorem box27031_1_gram0_checked : box27031_1_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_start = true :=
  Tree.checkToFrom_split_eq box27031_1_gram0_run box27031_1_gram0_left_eq box27031_1_gram0_right_eq box27031_1_gram1_checked box27031_1_gram336_checked

def box27031_1 : CoherenceTree 12 := .box box27031_1_gram0

theorem box27031_1_checked : box27031_1.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27031_1_gram0)
    box27031_1_start_eq box27031_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
