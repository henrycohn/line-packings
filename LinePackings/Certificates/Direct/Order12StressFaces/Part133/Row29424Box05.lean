module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.box29424_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.box29424_5_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.box29424_5_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.box29424_5_gram36

/-! # Gram checks for row 29424 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_5_gram9 : Tree 12 := .split 0 0x0 0 8 (161815283517271) box29424_5_gram10 box29424_5_gram19
private theorem box29424_5_gram9_checked : box29424_5_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram9_run box29424_5_gram9_left_eq box29424_5_gram9_right_eq box29424_5_gram10_checked box29424_5_gram19_checked

def box29424_5_gram8 : Tree 12 := .split 0 0x0 2 4 (-101950244670196) box29424_5_gram9 box29424_5_gram36
private theorem box29424_5_gram8_checked : box29424_5_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram8_run box29424_5_gram8_left_eq box29424_5_gram8_right_eq box29424_5_gram9_checked box29424_5_gram36_checked

def box29424_5_gram0 : Tree 12 := .split 2 0x71407130 0 8 (117626068454432) box29424_5_gram1 box29424_5_gram8
private theorem box29424_5_gram0_checked : box29424_5_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_start = true :=
  Tree.checkToFrom_split_eq box29424_5_gram0_run box29424_5_gram0_left_eq box29424_5_gram0_right_eq box29424_5_gram1_checked box29424_5_gram8_checked

def box29424_5 : CoherenceTree 12 := .box box29424_5_gram0

theorem box29424_5_checked : box29424_5.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box29424_5_gram0)
    box29424_5_start_eq box29424_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
