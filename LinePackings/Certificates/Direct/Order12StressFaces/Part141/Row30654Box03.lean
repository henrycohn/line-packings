module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.box30654_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.box30654_3_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.box30654_3_gram50

/-! # Gram checks for row 30654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_3_gram1 : Tree 12 := .split 1 0x6472 6 8 (-111046945961444) box30654_3_gram2 box30654_3_gram11
private theorem box30654_3_gram1_checked : box30654_3_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram1_run box30654_3_gram1_left_eq box30654_3_gram1_right_eq box30654_3_gram2_checked box30654_3_gram11_checked

def box30654_3_gram0 : Tree 12 := .split 1 0xa384 6 7 (111046945961443) box30654_3_gram1 box30654_3_gram50
private theorem box30654_3_gram0_checked : box30654_3_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_start = true :=
  Tree.checkToFrom_split_eq box30654_3_gram0_run box30654_3_gram0_left_eq box30654_3_gram0_right_eq box30654_3_gram1_checked box30654_3_gram50_checked

def box30654_3 : CoherenceTree 12 := .box box30654_3_gram0

theorem box30654_3_checked : box30654_3.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30654_3_gram0)
    box30654_3_start_eq box30654_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
