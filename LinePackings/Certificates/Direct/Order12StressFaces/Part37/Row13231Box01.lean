module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01.box13231_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01.box13231_1_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01.box13231_1_gram50

/-! # Gram checks for row 13231 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_1_gram1 : Tree 12 := .split 0 0x0 4 7 (-104140002608186) box13231_1_gram2 box13231_1_gram27
private theorem box13231_1_gram1_checked : box13231_1_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram1_run box13231_1_gram1_left_eq box13231_1_gram1_right_eq box13231_1_gram2_checked box13231_1_gram27_checked

def box13231_1_gram0 : Tree 12 := .split 11 0x2130321021303210213032102130321021303210b697 3 4 (109603744591009) box13231_1_gram1 box13231_1_gram50
private theorem box13231_1_gram0_checked : box13231_1_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_start = true :=
  Tree.checkToFrom_split_eq box13231_1_gram0_run box13231_1_gram0_left_eq box13231_1_gram0_right_eq box13231_1_gram1_checked box13231_1_gram50_checked

def box13231_1 : CoherenceTree 12 := .box box13231_1_gram0

theorem box13231_1_checked : box13231_1.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box13231_1_gram0)
    box13231_1_start_eq box13231_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
