module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.box21110_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.box21110_6_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.box21110_6_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.box21110_6_gram36

/-! # Gram checks for row 21110 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_6_gram18 : Tree 12 := .split 0 0x0 1 2 (81195570109521) box21110_6_gram19 box21110_6_gram36
private theorem box21110_6_gram18_checked : box21110_6_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram18_run box21110_6_gram18_left_eq box21110_6_gram18_right_eq box21110_6_gram19_checked box21110_6_gram36_checked

def box21110_6_gram4 : Tree 12 := .split 0 0x0 0 7 (166501492291846) box21110_6_gram5 box21110_6_gram18
private theorem box21110_6_gram4_checked : box21110_6_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram4_run box21110_6_gram4_left_eq box21110_6_gram4_right_eq box21110_6_gram5_checked box21110_6_gram18_checked

def box21110_6_gram0 : Tree 12 := .split 12 0x543232108463425321539043853132606340213063103210 0 7 (126629050096650) box21110_6_gram1 box21110_6_gram4
private theorem box21110_6_gram0_checked : box21110_6_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_start = true :=
  Tree.checkToFrom_split_eq box21110_6_gram0_run box21110_6_gram0_left_eq box21110_6_gram0_right_eq box21110_6_gram1_checked box21110_6_gram4_checked

def box21110_6 : CoherenceTree 12 := .box box21110_6_gram0

theorem box21110_6_checked : box21110_6.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21110_6_gram0)
    box21110_6_start_eq box21110_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
