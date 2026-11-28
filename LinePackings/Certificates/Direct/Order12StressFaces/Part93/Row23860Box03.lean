module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box03.box23860_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box03.box23860_3_gram16

/-! # Gram checks for row 23860 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_3_gram0 : Tree 12 := .split 12 0x215321303210215371528051502121303210215361402130 1 11 (109871822293413) box23860_3_gram1 box23860_3_gram16
private theorem box23860_3_gram0_checked : box23860_3_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_start = true :=
  Tree.checkToFrom_split_eq box23860_3_gram0_run box23860_3_gram0_left_eq box23860_3_gram0_right_eq box23860_3_gram1_checked box23860_3_gram16_checked

def box23860_3 : CoherenceTree 12 := .box box23860_3_gram0

theorem box23860_3_checked : box23860_3.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (204342036998912, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (204342036998912, 204526754952379)) (t := box23860_3_gram0)
    box23860_3_start_eq box23860_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
