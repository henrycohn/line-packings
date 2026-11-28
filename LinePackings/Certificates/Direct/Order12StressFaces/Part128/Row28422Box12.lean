module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12.box28422_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12.box28422_12_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12.box28422_12_gram28

/-! # Gram checks for row 28422 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box28422_12_gram6 : Tree 12 := .split 0 0x0 4 7 (-117589355706549) box28422_12_gram7 box28422_12_gram28
private theorem box28422_12_gram6_checked : box28422_12_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram6_run box28422_12_gram6_left_eq box28422_12_gram6_right_eq box28422_12_gram7_checked box28422_12_gram28_checked

def box28422_12_gram0 : Tree 12 := .split 7 0x2130321054a3a053a04390439531 0 7 (117589355706549) box28422_12_gram1 box28422_12_gram6
private theorem box28422_12_gram0_checked : box28422_12_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_start = true :=
  Tree.checkToFrom_split_eq box28422_12_gram0_run box28422_12_gram0_left_eq box28422_12_gram0_right_eq box28422_12_gram1_checked box28422_12_gram6_checked

def box28422_12 : CoherenceTree 12 := .box box28422_12_gram0

theorem box28422_12_checked : box28422_12.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box28422_12_gram0)
    box28422_12_start_eq box28422_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
