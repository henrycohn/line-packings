module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.box29675_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.box29675_3_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.box29675_3_gram28

/-! # Gram checks for row 29675 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_3_gram6 : Tree 12 := .split 0 0x0 0 8 (113378073571005) box29675_3_gram7 box29675_3_gram28
private theorem box29675_3_gram6_checked : box29675_3_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram6_run box29675_3_gram6_left_eq box29675_3_gram6_right_eq box29675_3_gram7_checked box29675_3_gram28_checked

def box29675_3_gram0 : Tree 12 := .split 6 0xb491a94090a4b152b052a470 1 8 (-111046945961444) box29675_3_gram1 box29675_3_gram6
private theorem box29675_3_gram0_checked : box29675_3_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_start = true :=
  Tree.checkToFrom_split_eq box29675_3_gram0_run box29675_3_gram0_left_eq box29675_3_gram0_right_eq box29675_3_gram1_checked box29675_3_gram6_checked

def box29675_3 : CoherenceTree 12 := .box box29675_3_gram0

theorem box29675_3_checked : box29675_3.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box29675_3_gram0)
    box29675_3_start_eq box29675_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
