module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box05.box23860_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box05.box23860_5_gram22

/-! # Gram checks for row 23860 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_5_gram0 : Tree 12 := .split 9 0x215321303210215321303210215394602130 1 11 (110593422978630) box23860_5_gram1 box23860_5_gram22
private theorem box23860_5_gram0_checked : box23860_5_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_start = true :=
  Tree.checkToFrom_split_eq box23860_5_gram0_run box23860_5_gram0_left_eq box23860_5_gram0_right_eq box23860_5_gram1_checked box23860_5_gram22_checked

def box23860_5 : CoherenceTree 12 := .box box23860_5_gram0

theorem box23860_5_checked : box23860_5.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (204711472905845, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (204711472905845, 204896190859312)) (t := box23860_5_gram0)
    box23860_5_start_eq box23860_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
