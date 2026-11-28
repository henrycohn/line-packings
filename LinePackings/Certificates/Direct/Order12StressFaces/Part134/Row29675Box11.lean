module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11.box29675_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11.box29675_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11.box29675_11_gram36

/-! # Gram checks for row 29675 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_11_gram2 : Tree 12 := .split 0 0x0 0 8 (115688162351394) box29675_11_gram3 box29675_11_gram36
private theorem box29675_11_gram2_checked : box29675_11_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram2_run box29675_11_gram2_left_eq box29675_11_gram2_right_eq box29675_11_gram3_checked box29675_11_gram36_checked

def box29675_11_gram0 : Tree 12 := .split 5 0xb152b052b491a4708130 1 8 (-114377689756323) box29675_11_gram1 box29675_11_gram2
private theorem box29675_11_gram0_checked : box29675_11_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_start = true :=
  Tree.checkToFrom_split_eq box29675_11_gram0_run box29675_11_gram0_left_eq box29675_11_gram0_right_eq box29675_11_gram1_checked box29675_11_gram2_checked

def box29675_11 : CoherenceTree 12 := .box box29675_11_gram0

theorem box29675_11_checked : box29675_11.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29675_11_gram0)
    box29675_11_start_eq box29675_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
