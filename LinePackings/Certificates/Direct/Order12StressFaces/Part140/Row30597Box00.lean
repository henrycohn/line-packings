module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box00.box30597_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box00.box30597_0_gram26

/-! # Gram checks for row 30597 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_0_gram0 : Tree 12 := .split 10 0xa675a47521757154a7b2b7a2b5a2547171602160 1 10 (121189748390332) box30597_0_gram1 box30597_0_gram26
private theorem box30597_0_gram0_checked : box30597_0_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_start = true :=
  Tree.checkToFrom_split_eq box30597_0_gram0_run box30597_0_gram0_left_eq box30597_0_gram0_right_eq box30597_0_gram1_checked box30597_0_gram26_checked

def box30597_0 : CoherenceTree 12 := .box box30597_0_gram0

theorem box30597_0_checked : box30597_0.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30597_0_gram0)
    box30597_0_start_eq box30597_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
