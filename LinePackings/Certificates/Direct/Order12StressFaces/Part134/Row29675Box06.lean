module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.box29675_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.box29675_6_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.box29675_6_gram32

/-! # Gram checks for row 29675 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_6_gram4 : Tree 12 := .split 0 0x0 0 8 (115294288355272) box29675_6_gram5 box29675_6_gram32
private theorem box29675_6_gram4_checked : box29675_6_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram4_run box29675_6_gram4_left_eq box29675_6_gram4_right_eq box29675_6_gram5_checked box29675_6_gram32_checked

def box29675_6_gram0 : Tree 12 := .split 4 0xb491b152b052a470 1 8 (-113219021286511) box29675_6_gram1 box29675_6_gram4
private theorem box29675_6_gram0_checked : box29675_6_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_start = true :=
  Tree.checkToFrom_split_eq box29675_6_gram0_run box29675_6_gram0_left_eq box29675_6_gram0_right_eq box29675_6_gram1_checked box29675_6_gram4_checked

def box29675_6 : CoherenceTree 12 := .box box29675_6_gram0

theorem box29675_6_checked : box29675_6.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box29675_6_gram0)
    box29675_6_start_eq box29675_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
