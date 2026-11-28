module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.box21110_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.box21110_7_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.box21110_7_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.box21110_7_gram40

/-! # Gram checks for row 21110 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_7_gram20 : Tree 12 := .split 0 0x0 1 2 (81964124993125) box21110_7_gram21 box21110_7_gram40
private theorem box21110_7_gram20_checked : box21110_7_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram20_run box21110_7_gram20_left_eq box21110_7_gram20_right_eq box21110_7_gram21_checked box21110_7_gram40_checked

def box21110_7_gram4 : Tree 12 := .split 1 0x2130 0 7 (166889176603343) box21110_7_gram5 box21110_7_gram20
private theorem box21110_7_gram4_checked : box21110_7_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram4_run box21110_7_gram4_left_eq box21110_7_gram4_right_eq box21110_7_gram5_checked box21110_7_gram20_checked

def box21110_7_gram0 : Tree 12 := .split 12 0x543232108463425321539043853132606340213063103210 0 7 (127034982812710) box21110_7_gram1 box21110_7_gram4
private theorem box21110_7_gram0_checked : box21110_7_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_start = true :=
  Tree.checkToFrom_split_eq box21110_7_gram0_run box21110_7_gram0_left_eq box21110_7_gram0_right_eq box21110_7_gram1_checked box21110_7_gram4_checked

def box21110_7 : CoherenceTree 12 := .box box21110_7_gram0

theorem box21110_7_checked : box21110_7.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21110_7_gram0)
    box21110_7_start_eq box21110_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
