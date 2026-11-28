module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08.box30597_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08.box30597_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08.box30597_8_gram32

/-! # Gram checks for row 30597 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_8_gram28 : Tree 12 := .split 2 0xb1a581a5 1 2 (113092620262337) box30597_8_gram29 box30597_8_gram32
private theorem box30597_8_gram28_checked : box30597_8_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram28_run box30597_8_gram28_left_eq box30597_8_gram28_right_eq box30597_8_gram29_checked box30597_8_gram32_checked

def box30597_8_gram0 : Tree 12 := .split 9 0xa675a475a17521757154a7b2b7a254712160 1 10 (134559762537680) box30597_8_gram1 box30597_8_gram28
private theorem box30597_8_gram0_checked : box30597_8_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_start = true :=
  Tree.checkToFrom_split_eq box30597_8_gram0_run box30597_8_gram0_left_eq box30597_8_gram0_right_eq box30597_8_gram1_checked box30597_8_gram28_checked

def box30597_8 : CoherenceTree 12 := .box box30597_8_gram0

theorem box30597_8_checked : box30597_8.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30597_8_gram0)
    box30597_8_start_eq box30597_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
