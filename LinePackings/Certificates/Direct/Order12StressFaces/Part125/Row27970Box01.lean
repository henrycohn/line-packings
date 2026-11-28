module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box01.box27970_1_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box01.box27970_1_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box01.box27970_1_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box01.box27970_1_gram58

/-! # Gram checks for row 27970 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_1_gram2 : Tree 12 := .split 0 0x0 1 11 (62142239410324) box27970_1_gram3 box27970_1_gram24
private theorem box27970_1_gram2_checked : box27970_1_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram2_run box27970_1_gram2_left_eq box27970_1_gram2_right_eq box27970_1_gram3_checked box27970_1_gram24_checked

def box27970_1_gram1 : Tree 12 := .split 0 0x0 3 11 (-109603744591010) box27970_1_gram2 box27970_1_gram33
private theorem box27970_1_gram1_checked : box27970_1_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram1_run box27970_1_gram1_left_eq box27970_1_gram1_right_eq box27970_1_gram2_checked box27970_1_gram33_checked

def box27970_1_gram0 : Tree 12 := .split 14 0x321021303210213032102130321021303210a093213061b896a5a395 1 11 (109603744591009) box27970_1_gram1 box27970_1_gram58
private theorem box27970_1_gram0_checked : box27970_1_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_start = true :=
  Tree.checkToFrom_split_eq box27970_1_gram0_run box27970_1_gram0_left_eq box27970_1_gram0_right_eq box27970_1_gram1_checked box27970_1_gram58_checked

def box27970_1 : CoherenceTree 12 := .box box27970_1_gram0

theorem box27970_1_checked : box27970_1.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27970_1_gram0)
    box27970_1_start_eq box27970_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
