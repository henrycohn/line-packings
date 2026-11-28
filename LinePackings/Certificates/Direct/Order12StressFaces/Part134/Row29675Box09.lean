module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.box29675_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.box29675_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.box29675_9_gram32

/-! # Gram checks for row 29675 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_9_gram2 : Tree 12 := .split 0 0x0 0 8 (115545919763295) box29675_9_gram3 box29675_9_gram32
private theorem box29675_9_gram2_checked : box29675_9_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram2_run box29675_9_gram2_left_eq box29675_9_gram2_right_eq box29675_9_gram3_checked box29675_9_gram32_checked

def box29675_9_gram0 : Tree 12 := .split 4 0xb491b152b052a470 1 8 (-114872357371954) box29675_9_gram1 box29675_9_gram2
private theorem box29675_9_gram0_checked : box29675_9_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_start = true :=
  Tree.checkToFrom_split_eq box29675_9_gram0_run box29675_9_gram0_left_eq box29675_9_gram0_right_eq box29675_9_gram1_checked box29675_9_gram2_checked

def box29675_9 : CoherenceTree 12 := .box box29675_9_gram0

theorem box29675_9_checked : box29675_9.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box29675_9_gram0)
    box29675_9_start_eq box29675_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
