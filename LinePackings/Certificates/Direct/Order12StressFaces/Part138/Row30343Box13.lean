module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13.box30343_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13.box30343_13_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13.box30343_13_gram28

/-! # Gram checks for row 30343 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_13_gram1 : Tree 12 := .split 0 0x0 1 7 (-137306811017050) box30343_13_gram2 box30343_13_gram13
private theorem box30343_13_gram1_checked : box30343_13_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram1_run box30343_13_gram1_left_eq box30343_13_gram1_right_eq box30343_13_gram2_checked box30343_13_gram13_checked

def box30343_13_gram0 : Tree 12 := .split 9 0x74ba6398ba86a9b4a1b471b4879371937230 1 7 (-87233842806907) box30343_13_gram1 box30343_13_gram28
private theorem box30343_13_gram0_checked : box30343_13_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_start = true :=
  Tree.checkToFrom_split_eq box30343_13_gram0_run box30343_13_gram0_left_eq box30343_13_gram0_right_eq box30343_13_gram1_checked box30343_13_gram28_checked

def box30343_13 : CoherenceTree 12 := .box box30343_13_gram0

theorem box30343_13_checked : box30343_13.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30343_13_gram0)
    box30343_13_start_eq box30343_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
