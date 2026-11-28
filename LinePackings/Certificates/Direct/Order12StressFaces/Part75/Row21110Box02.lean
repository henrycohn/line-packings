module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02.box21110_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02.box21110_2_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02.box21110_2_gram16

/-! # Gram checks for row 21110 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_2_gram4 : Tree 12 := .split 9 0x213032102153213032102153213032102153 0 7 (164930221902197) box21110_2_gram5 box21110_2_gram16
private theorem box21110_2_gram4_checked : box21110_2_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram4_run box21110_2_gram4_left_eq box21110_2_gram4_right_eq box21110_2_gram5_checked box21110_2_gram16_checked

def box21110_2_gram0 : Tree 12 := .split 15 0x543242312130321084634253215386439043853132606340213063103210 0 7 (124964252945082) box21110_2_gram1 box21110_2_gram4
private theorem box21110_2_gram0_checked : box21110_2_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_start = true :=
  Tree.checkToFrom_split_eq box21110_2_gram0_run box21110_2_gram0_left_eq box21110_2_gram0_right_eq box21110_2_gram1_checked box21110_2_gram4_checked

def box21110_2 : CoherenceTree 12 := .box box21110_2_gram0

theorem box21110_2_checked : box21110_2.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box21110_2_gram0)
    box21110_2_start_eq box21110_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
