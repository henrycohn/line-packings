module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box03.box30597_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box03.box30597_3_gram28

/-! # Gram checks for row 30597 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_3_gram0 : Tree 12 := .split 11 0x71545471a675a17521757154a7b2b7a2b5a254712160 1 10 (125951611848860) box30597_3_gram1 box30597_3_gram28
private theorem box30597_3_gram0_checked : box30597_3_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_start = true :=
  Tree.checkToFrom_split_eq box30597_3_gram0_run box30597_3_gram0_left_eq box30597_3_gram0_right_eq box30597_3_gram1_checked box30597_3_gram28_checked

def box30597_3 : CoherenceTree 12 := .box box30597_3_gram0

theorem box30597_3_checked : box30597_3.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30597_3_gram0)
    box30597_3_start_eq box30597_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
