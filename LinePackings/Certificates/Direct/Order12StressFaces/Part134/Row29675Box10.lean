module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.box29675_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.box29675_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.box29675_10_gram34

/-! # Gram checks for row 29675 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_10_gram2 : Tree 12 := .split 0 0x0 0 8 (115619683091268) box29675_10_gram3 box29675_10_gram34
private theorem box29675_10_gram2_checked : box29675_10_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram2_run box29675_10_gram2_left_eq box29675_10_gram2_right_eq box29675_10_gram3_checked box29675_10_gram34_checked

def box29675_10_gram0 : Tree 12 := .split 4 0xb491b152b052a470 1 8 (-114751105955988) box29675_10_gram1 box29675_10_gram2
private theorem box29675_10_gram0_checked : box29675_10_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_start = true :=
  Tree.checkToFrom_split_eq box29675_10_gram0_run box29675_10_gram0_left_eq box29675_10_gram0_right_eq box29675_10_gram1_checked box29675_10_gram2_checked

def box29675_10 : CoherenceTree 12 := .box box29675_10_gram0

theorem box29675_10_checked : box29675_10.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29675_10_gram0)
    box29675_10_start_eq box29675_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
