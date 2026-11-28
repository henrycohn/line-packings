module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.box29675_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.box29675_7_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.box29675_7_gram34

/-! # Gram checks for row 29675 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29675_7_gram4 : Tree 12 := .split 0 0x0 0 8 (115383091528045) box29675_7_gram5 box29675_7_gram34
private theorem box29675_7_gram4_checked : box29675_7_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram4_run box29675_7_gram4_left_eq box29675_7_gram4_right_eq box29675_7_gram5_checked box29675_7_gram34_checked

def box29675_7_gram0 : Tree 12 := .split 5 0xb491b152b0525480a470 1 8 (-113944985933378) box29675_7_gram1 box29675_7_gram4
private theorem box29675_7_gram0_checked : box29675_7_gram0.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_start = true :=
  Tree.checkToFrom_split_eq box29675_7_gram0_run box29675_7_gram0_left_eq box29675_7_gram0_right_eq box29675_7_gram1_checked box29675_7_gram4_checked

def box29675_7 : CoherenceTree 12 := .box box29675_7_gram0

theorem box29675_7_checked : box29675_7.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29675Pattern) (s := row29675Orientation.signs) (cuts := row29675Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box29675_7_gram0)
    box29675_7_start_eq box29675_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
