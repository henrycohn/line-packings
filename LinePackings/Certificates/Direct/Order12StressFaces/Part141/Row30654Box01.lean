module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01.box30654_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01.box30654_1_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01.box30654_1_gram56

/-! # Gram checks for row 30654 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_1_gram1 : Tree 12 := .split 0 0x0 6 8 (-109603744591010) box30654_1_gram2 box30654_1_gram17
private theorem box30654_1_gram1_checked : box30654_1_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram1_run box30654_1_gram1_left_eq box30654_1_gram1_right_eq box30654_1_gram2_checked box30654_1_gram17_checked

def box30654_1_gram0 : Tree 12 := .split 0 0x0 6 7 (109603744591009) box30654_1_gram1 box30654_1_gram56
private theorem box30654_1_gram0_checked : box30654_1_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_start = true :=
  Tree.checkToFrom_split_eq box30654_1_gram0_run box30654_1_gram0_left_eq box30654_1_gram0_right_eq box30654_1_gram1_checked box30654_1_gram56_checked

def box30654_1 : CoherenceTree 12 := .box box30654_1_gram0

theorem box30654_1_checked : box30654_1.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30654_1_gram0)
    box30654_1_start_eq box30654_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
