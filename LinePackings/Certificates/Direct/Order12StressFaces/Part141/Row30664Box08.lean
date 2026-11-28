module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box08.box30664_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box08.box30664_8_gram22

/-! # Gram checks for row 30664 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30664_8_gram0 : Tree 12 := .split 8 0xb9a6a6b821947094a6b3409297424091 6 7 (116858542213402) box30664_8_gram1 box30664_8_gram22
private theorem box30664_8_gram0_checked : box30664_8_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_start = true :=
  Tree.checkToFrom_split_eq box30664_8_gram0_run box30664_8_gram0_left_eq box30664_8_gram0_right_eq box30664_8_gram1_checked box30664_8_gram22_checked

def box30664_8 : CoherenceTree 12 := .box box30664_8_gram0

theorem box30664_8_checked : box30664_8.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30664_8_gram0)
    box30664_8_start_eq box30664_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
