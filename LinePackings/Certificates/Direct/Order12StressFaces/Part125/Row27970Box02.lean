module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.box27970_2_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.box27970_2_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.box27970_2_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.box27970_2_gram58

/-! # Gram checks for row 27970 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_2_gram2 : Tree 12 := .split 0 0x0 1 11 (63039195157742) box27970_2_gram3 box27970_2_gram24
private theorem box27970_2_gram2_checked : box27970_2_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram2_run box27970_2_gram2_left_eq box27970_2_gram2_right_eq box27970_2_gram3_checked box27970_2_gram24_checked

def box27970_2_gram1 : Tree 12 := .split 0 0x0 3 11 (-110324860391599) box27970_2_gram2 box27970_2_gram33
private theorem box27970_2_gram1_checked : box27970_2_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram1_run box27970_2_gram1_left_eq box27970_2_gram1_right_eq box27970_2_gram2_checked box27970_2_gram33_checked

def box27970_2_gram0 : Tree 12 := .split 10 0x3210213032102130321021303210a093a39596b4 1 11 (110324860391599) box27970_2_gram1 box27970_2_gram58
private theorem box27970_2_gram0_checked : box27970_2_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_start = true :=
  Tree.checkToFrom_split_eq box27970_2_gram0_run box27970_2_gram0_left_eq box27970_2_gram0_right_eq box27970_2_gram1_checked box27970_2_gram58_checked

def box27970_2 : CoherenceTree 12 := .box box27970_2_gram0

theorem box27970_2_checked : box27970_2.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27970_2_gram0)
    box27970_2_start_eq box27970_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
