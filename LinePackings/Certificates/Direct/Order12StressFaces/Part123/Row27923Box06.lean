module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06.box27923_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06.box27923_6_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06.box27923_6_gram28

/-! # Gram checks for row 27923 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_6_gram2 : Tree 12 := .split 0 0x0 3 7 (115447380884958) box27923_6_gram3 box27923_6_gram28
private theorem box27923_6_gram2_checked : box27923_6_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_6_gram2_run box27923_6_gram2_left_eq box27923_6_gram2_right_eq box27923_6_gram3_checked box27923_6_gram28_checked

def box27923_6_gram0 : Tree 12 := .split 3 0x3210b1522150 1 7 (-113219021286511) box27923_6_gram1 box27923_6_gram2
private theorem box27923_6_gram0_checked : box27923_6_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_start = true :=
  Tree.checkToFrom_split_eq box27923_6_gram0_run box27923_6_gram0_left_eq box27923_6_gram0_right_eq box27923_6_gram1_checked box27923_6_gram2_checked

def box27923_6 : CoherenceTree 12 := .box box27923_6_gram0

theorem box27923_6_checked : box27923_6.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27923_6_gram0)
    box27923_6_start_eq box27923_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
