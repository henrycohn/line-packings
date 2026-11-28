module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.box21110_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.box21110_8_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.box21110_8_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.box21110_8_gram42

/-! # Gram checks for row 21110 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_8_gram22 : Tree 12 := .split 0 0x0 1 2 (82735117233001) box21110_8_gram23 box21110_8_gram42
private theorem box21110_8_gram22_checked : box21110_8_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram22_run box21110_8_gram22_left_eq box21110_8_gram22_right_eq box21110_8_gram23_checked box21110_8_gram42_checked

def box21110_8_gram4 : Tree 12 := .split 1 0x2130 0 7 (167274654598467) box21110_8_gram5 box21110_8_gram22
private theorem box21110_8_gram4_checked : box21110_8_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram4_run box21110_8_gram4_left_eq box21110_8_gram4_right_eq box21110_8_gram5_checked box21110_8_gram22_checked

def box21110_8_gram0 : Tree 12 := .split 12 0x543232102153846390438531426032606340213063103210 0 7 (127436502896026) box21110_8_gram1 box21110_8_gram4
private theorem box21110_8_gram0_checked : box21110_8_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_start = true :=
  Tree.checkToFrom_split_eq box21110_8_gram0_run box21110_8_gram0_left_eq box21110_8_gram0_right_eq box21110_8_gram1_checked box21110_8_gram4_checked

def box21110_8 : CoherenceTree 12 := .box box21110_8_gram0

theorem box21110_8_checked : box21110_8.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21110_8_gram0)
    box21110_8_start_eq box21110_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
