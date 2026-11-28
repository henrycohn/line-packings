module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.box30343_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.box30343_15_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.box30343_15_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.box30343_15_gram50

/-! # Gram checks for row 30343 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_15_gram1 : Tree 12 := .split 0 0x0 1 7 (-137988317948123) box30343_15_gram2 box30343_15_gram13
private theorem box30343_15_gram1_checked : box30343_15_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram1_run box30343_15_gram1_left_eq box30343_15_gram1_right_eq box30343_15_gram2_checked box30343_15_gram13_checked

def box30343_15_gram28 : Tree 12 := .split 0 0x0 1 7 (-43638365659637) box30343_15_gram29 box30343_15_gram50
private theorem box30343_15_gram28_checked : box30343_15_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram28_run box30343_15_gram28_left_eq box30343_15_gram28_right_eq box30343_15_gram29_checked box30343_15_gram50_checked

def box30343_15_gram0 : Tree 12 := .split 11 0x74ba64a86398ba86a98675b4a1b471b4879371937230 1 7 (-90813341803880) box30343_15_gram1 box30343_15_gram28
private theorem box30343_15_gram0_checked : box30343_15_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_start = true :=
  Tree.checkToFrom_split_eq box30343_15_gram0_run box30343_15_gram0_left_eq box30343_15_gram0_right_eq box30343_15_gram1_checked box30343_15_gram28_checked

def box30343_15 : CoherenceTree 12 := .box box30343_15_gram0

theorem box30343_15_checked : box30343_15.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30343_15_gram0)
    box30343_15_start_eq box30343_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
