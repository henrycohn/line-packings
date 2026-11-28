module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box05.box27923_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box05.box27923_5_gram2

/-! # Gram checks for row 27923 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_5_gram0 : Tree 12 := .split 2 0xb152b052 1 7 (-112494026408898) box27923_5_gram1 box27923_5_gram2
private theorem box27923_5_gram0_checked : box27923_5_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_start = true :=
  Tree.checkToFrom_split_eq box27923_5_gram0_run box27923_5_gram0_left_eq box27923_5_gram0_right_eq box27923_5_gram1_checked box27923_5_gram2_checked

def box27923_5 : CoherenceTree 12 := .box box27923_5_gram0

theorem box27923_5_checked : box27923_5.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27923_5_gram0)
    box27923_5_start_eq box27923_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
