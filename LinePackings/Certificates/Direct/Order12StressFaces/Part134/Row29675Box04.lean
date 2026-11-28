module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.box29675_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.box29675_4_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.box29675_4_gram28

/-! # Gram checks for row 29675 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_4_gram4 : Tree 12 := .split 0 0x0 0 8 (114066519206825) box29675_4_gram5 box29675_4_gram28
private theorem box29675_4_gram4_checked : box29675_4_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram4_run box29675_4_gram4_left_eq box29675_4_gram4_right_eq box29675_4_gram5_checked box29675_4_gram28_checked

def box29675_4_gram0 : Tree 12 := .split 6 0xb491a94090a4b152b052a470 1 8 (-111770001300544) box29675_4_gram1 box29675_4_gram4
private theorem box29675_4_gram0_checked : box29675_4_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_start = true :=
  Tree.checkToFrom_split_eq box29675_4_gram0_run box29675_4_gram0_left_eq box29675_4_gram0_right_eq box29675_4_gram1_checked box29675_4_gram4_checked

def box29675_4 : CoherenceTree 12 := .box box29675_4_gram0

theorem box29675_4_checked : box29675_4.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29675_4_gram0)
    box29675_4_start_eq box29675_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
