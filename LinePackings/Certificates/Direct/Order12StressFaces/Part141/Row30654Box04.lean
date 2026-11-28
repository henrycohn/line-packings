module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04.box30654_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04.box30654_4_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04.box30654_4_gram50

/-! # Gram checks for row 30654 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_4_gram1 : Tree 12 := .split 0 0x0 6 8 (-111770001300544) box30654_4_gram2 box30654_4_gram11
private theorem box30654_4_gram1_checked : box30654_4_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram1_run box30654_4_gram1_left_eq box30654_4_gram1_right_eq box30654_4_gram2_checked box30654_4_gram11_checked

def box30654_4_gram0 : Tree 12 := .split 1 0xa384 6 7 (111770001300543) box30654_4_gram1 box30654_4_gram50
private theorem box30654_4_gram0_checked : box30654_4_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_start = true :=
  Tree.checkToFrom_split_eq box30654_4_gram0_run box30654_4_gram0_left_eq box30654_4_gram0_right_eq box30654_4_gram1_checked box30654_4_gram50_checked

def box30654_4 : CoherenceTree 12 := .box box30654_4_gram0

theorem box30654_4_checked : box30654_4.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30654_4_gram0)
    box30654_4_start_eq box30654_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
