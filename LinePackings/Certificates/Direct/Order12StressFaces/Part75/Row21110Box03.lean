module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.box21110_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.box21110_3_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.box21110_3_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.box21110_3_gram28

/-! # Gram checks for row 21110 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_3_gram16 : Tree 12 := .split 0 0x0 1 2 (78904284305223) box21110_3_gram17 box21110_3_gram28
private theorem box21110_3_gram16_checked : box21110_3_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_3_gram16_run box21110_3_gram16_left_eq box21110_3_gram16_right_eq box21110_3_gram17_checked box21110_3_gram28_checked

def box21110_3_gram4 : Tree 12 := .split 0 0x0 0 7 (165325978473082) box21110_3_gram5 box21110_3_gram16
private theorem box21110_3_gram4_checked : box21110_3_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_3_gram4_run box21110_3_gram4_left_eq box21110_3_gram4_right_eq box21110_3_gram5_checked box21110_3_gram16_checked

def box21110_3_gram0 : Tree 12 := .split 13 0x5432321021533210846342532153904385316340213063103210 0 7 (125386330179920) box21110_3_gram1 box21110_3_gram4
private theorem box21110_3_gram0_checked : box21110_3_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_start = true :=
  Tree.checkToFrom_split_eq box21110_3_gram0_run box21110_3_gram0_left_eq box21110_3_gram0_right_eq box21110_3_gram1_checked box21110_3_gram4_checked

def box21110_3 : CoherenceTree 12 := .box box21110_3_gram0

theorem box21110_3_checked : box21110_3.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21110_3_gram0)
    box21110_3_start_eq box21110_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
