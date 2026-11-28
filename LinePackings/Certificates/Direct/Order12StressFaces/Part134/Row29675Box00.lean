module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box00.box29675_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box00.box29675_0_gram6

/-! # Gram checks for row 29675 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_0_gram0 : Tree 12 := .split 7 0xb4915021a94090a4b152b052a470 1 8 (-108883598559678) box29675_0_gram1 box29675_0_gram6
private theorem box29675_0_gram0_checked : box29675_0_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_0_start = true :=
  Tree.checkToFrom_split_eq box29675_0_gram0_run box29675_0_gram0_left_eq box29675_0_gram0_right_eq box29675_0_gram1_checked box29675_0_gram6_checked

def box29675_0 : CoherenceTree 12 := .box box29675_0_gram0

theorem box29675_0_checked : box29675_0.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box29675_0_gram0)
    box29675_0_start_eq box29675_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
