module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.box30343_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.box30343_14_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.box30343_14_gram28

/-! # Gram checks for row 30343 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_14_gram1 : Tree 12 := .split 0 0x0 1 7 (-137643289505129) box30343_14_gram2 box30343_14_gram13
private theorem box30343_14_gram1_checked : box30343_14_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram1_run box30343_14_gram1_left_eq box30343_14_gram1_right_eq box30343_14_gram2_checked box30343_14_gram13_checked

def box30343_14_gram0 : Tree 12 := .split 9 0x74ba64a8ba8675b4a1b471b4879371937230 1 7 (-89008832819740) box30343_14_gram1 box30343_14_gram28
private theorem box30343_14_gram0_checked : box30343_14_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_start = true :=
  Tree.checkToFrom_split_eq box30343_14_gram0_run box30343_14_gram0_left_eq box30343_14_gram0_right_eq box30343_14_gram1_checked box30343_14_gram28_checked

def box30343_14 : CoherenceTree 12 := .box box30343_14_gram0

theorem box30343_14_checked : box30343_14.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30343_14_gram0)
    box30343_14_start_eq box30343_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
