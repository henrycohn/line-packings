module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07.box28422_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07.box28422_7_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07.box28422_7_gram22

/-! # Gram checks for row 28422 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box28422_7_gram6 : Tree 12 := .split 1 0x7120 4 7 (-113944985933378) box28422_7_gram7 box28422_7_gram22
private theorem box28422_7_gram6_checked : box28422_7_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_7_gram6_run box28422_7_gram6_left_eq box28422_7_gram6_right_eq box28422_7_gram7_checked box28422_7_gram22_checked

def box28422_7_gram0 : Tree 12 := .split 9 0x2130321054a3a0439043b481953121303210 0 7 (113944985933378) box28422_7_gram1 box28422_7_gram6
private theorem box28422_7_gram0_checked : box28422_7_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_start = true :=
  Tree.checkToFrom_split_eq box28422_7_gram0_run box28422_7_gram0_left_eq box28422_7_gram0_right_eq box28422_7_gram1_checked box28422_7_gram6_checked

def box28422_7 : CoherenceTree 12 := .box box28422_7_gram0

theorem box28422_7_checked : box28422_7.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box28422_7_gram0)
    box28422_7_start_eq box28422_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
