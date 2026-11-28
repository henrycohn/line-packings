module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.box27970_5_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.box27970_5_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.box27970_5_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.box27970_5_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.box27970_5_gram66

/-! # Gram checks for row 27970 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_5_gram2 : Tree 12 := .split 0 0x0 1 11 (65738790323292) box27970_5_gram3 box27970_5_gram28
private theorem box27970_5_gram2_checked : box27970_5_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram2_run box27970_5_gram2_left_eq box27970_5_gram2_right_eq box27970_5_gram3_checked box27970_5_gram28_checked

def box27970_5_gram39 : Tree 12 := .split 1 0xb093 1 11 (65738790323292) box27970_5_gram40 box27970_5_gram49
private theorem box27970_5_gram39_checked : box27970_5_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram39_run box27970_5_gram39_left_eq box27970_5_gram39_right_eq box27970_5_gram40_checked box27970_5_gram49_checked

def box27970_5_gram1 : Tree 12 := .split 0 0x0 3 11 (-112494026408898) box27970_5_gram2 box27970_5_gram39
private theorem box27970_5_gram1_checked : box27970_5_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram1_run box27970_5_gram1_left_eq box27970_5_gram1_right_eq box27970_5_gram2_checked box27970_5_gram39_checked

def box27970_5_gram0 : Tree 12 := .split 10 0x3210213032102130321021303210a0932130a395 1 11 (112494026408898) box27970_5_gram1 box27970_5_gram66
private theorem box27970_5_gram0_checked : box27970_5_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_start = true :=
  Tree.checkToFrom_split_eq box27970_5_gram0_run box27970_5_gram0_left_eq box27970_5_gram0_right_eq box27970_5_gram1_checked box27970_5_gram66_checked

def box27970_5 : CoherenceTree 12 := .box box27970_5_gram0

theorem box27970_5_checked : box27970_5.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27970_5_gram0)
    box27970_5_start_eq box27970_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
