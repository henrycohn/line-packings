module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08.box28422_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08.box28422_8_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08.box28422_8_gram22

/-! # Gram checks for row 28422 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box28422_8_gram6 : Tree 12 := .split 1 0x6390 4 7 (-114671920349500) box28422_8_gram7 box28422_8_gram22
private theorem box28422_8_gram6_checked : box28422_8_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_8_gram6_run box28422_8_gram6_left_eq box28422_8_gram6_right_eq box28422_8_gram7_checked box28422_8_gram22_checked

def box28422_8_gram0 : Tree 12 := .split 6 0x2130321054a3a04390439531 0 7 (114671920349500) box28422_8_gram1 box28422_8_gram6
private theorem box28422_8_gram0_checked : box28422_8_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_start = true :=
  Tree.checkToFrom_split_eq box28422_8_gram0_run box28422_8_gram0_left_eq box28422_8_gram0_right_eq box28422_8_gram1_checked box28422_8_gram6_checked

def box28422_8 : CoherenceTree 12 := .box box28422_8_gram0

theorem box28422_8_checked : box28422_8.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box28422_8_gram0)
    box28422_8_start_eq box28422_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
