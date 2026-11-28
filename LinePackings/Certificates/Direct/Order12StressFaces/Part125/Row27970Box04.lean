module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.box27970_4_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.box27970_4_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.box27970_4_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.box27970_4_gram66

/-! # Gram checks for row 27970 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_4_gram2 : Tree 12 := .split 0 0x0 1 11 (64837470614226) box27970_4_gram3 box27970_4_gram28
private theorem box27970_4_gram2_checked : box27970_4_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram2_run box27970_4_gram2_left_eq box27970_4_gram2_right_eq box27970_4_gram3_checked box27970_4_gram28_checked

def box27970_4_gram1 : Tree 12 := .split 0 0x0 3 11 (-111770001300544) box27970_4_gram2 box27970_4_gram39
private theorem box27970_4_gram1_checked : box27970_4_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram1_run box27970_4_gram1_left_eq box27970_4_gram1_right_eq box27970_4_gram2_checked box27970_4_gram39_checked

def box27970_4_gram0 : Tree 12 := .split 10 0x21303210213032102130321021303210a093a395 1 11 (111770001300543) box27970_4_gram1 box27970_4_gram66
private theorem box27970_4_gram0_checked : box27970_4_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_start = true :=
  Tree.checkToFrom_split_eq box27970_4_gram0_run box27970_4_gram0_left_eq box27970_4_gram0_right_eq box27970_4_gram1_checked box27970_4_gram66_checked

def box27970_4 : CoherenceTree 12 := .box box27970_4_gram0

theorem box27970_4_checked : box27970_4.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27970_4_gram0)
    box27970_4_start_eq box27970_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
