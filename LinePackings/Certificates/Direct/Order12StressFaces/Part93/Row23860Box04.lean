module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box04.box23860_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box04.box23860_4_gram18

/-! # Gram checks for row 23860 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_4_gram0 : Tree 12 := .split 3 0x215321303210 1 11 (110232501414865) box23860_4_gram1 box23860_4_gram18
private theorem box23860_4_gram0_checked : box23860_4_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_start = true :=
  Tree.checkToFrom_split_eq box23860_4_gram0_run box23860_4_gram0_left_eq box23860_4_gram0_right_eq box23860_4_gram1_checked box23860_4_gram18_checked

def box23860_4 : CoherenceTree 12 := .box box23860_4_gram0

theorem box23860_4_checked : box23860_4.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (204526754952379, 204711472905845) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204711472905845)) (t := box23860_4_gram0)
    box23860_4_start_eq box23860_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
