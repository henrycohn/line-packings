module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box01.box29675_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box01.box29675_1_gram6

/-! # Gram checks for row 29675 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_1_gram0 : Tree 12 := .split 7 0xb491a94090a47562b152b052a470 1 8 (-109603744591010) box29675_1_gram1 box29675_1_gram6
private theorem box29675_1_gram0_checked : box29675_1_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_start = true :=
  Tree.checkToFrom_split_eq box29675_1_gram0_run box29675_1_gram0_left_eq box29675_1_gram0_right_eq box29675_1_gram1_checked box29675_1_gram6_checked

def box29675_1 : CoherenceTree 12 := .box box29675_1_gram0

theorem box29675_1_checked : box29675_1.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box29675_1_gram0)
    box29675_1_start_eq box29675_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
