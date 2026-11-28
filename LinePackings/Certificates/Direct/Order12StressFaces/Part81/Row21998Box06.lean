module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box06.box21998_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box06.box21998_6_gram2

/-! # Gram checks for row 21998 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_6_gram0 : Tree 12 := .split 21 0x213032102153b1322130321021303210b253215321303210b275b7532153213032102153853121303210 0 8 (115447380884958) box21998_6_gram1 box21998_6_gram2
private theorem box21998_6_gram0_checked : box21998_6_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_start = true :=
  Tree.checkToFrom_split_eq box21998_6_gram0_run box21998_6_gram0_left_eq box21998_6_gram0_right_eq box21998_6_gram1_checked box21998_6_gram2_checked

def box21998_6 : CoherenceTree 12 := .box box21998_6_gram0

theorem box21998_6_checked : box21998_6.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21998_6_gram0)
    box21998_6_start_eq box21998_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
