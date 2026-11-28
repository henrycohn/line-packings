module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04.box21110_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04.box21110_4_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04.box21110_4_gram16

/-! # Gram checks for row 21110 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_4_gram4 : Tree 12 := .split 0 0x0 0 7 (165719820483288) box21110_4_gram5 box21110_4_gram16
private theorem box21110_4_gram4_checked : box21110_4_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram4_run box21110_4_gram4_left_eq box21110_4_gram4_right_eq box21110_4_gram5_checked box21110_4_gram16_checked

def box21110_4_gram0 : Tree 12 := .split 13 0x5432321021533210846342532153904385316340213063103210 0 7 (125804578293399) box21110_4_gram1 box21110_4_gram4
private theorem box21110_4_gram0_checked : box21110_4_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_start = true :=
  Tree.checkToFrom_split_eq box21110_4_gram0_run box21110_4_gram0_left_eq box21110_4_gram0_right_eq box21110_4_gram1_checked box21110_4_gram4_checked

def box21110_4 : CoherenceTree 12 := .box box21110_4_gram0

theorem box21110_4_checked : box21110_4.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21110_4_gram0)
    box21110_4_start_eq box21110_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
