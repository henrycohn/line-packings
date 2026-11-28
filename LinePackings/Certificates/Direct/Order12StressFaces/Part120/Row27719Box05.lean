module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box05.box27719_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box05.box27719_5_gram8

/-! # Gram checks for row 27719 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27719_5_gram0 : Tree 12 := .split 10 0x2130321021303210213052b6ba8663a5a953b041 0 6 (112494026408898) box27719_5_gram1 box27719_5_gram8
private theorem box27719_5_gram0_checked : box27719_5_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_start = true :=
  Tree.checkToFrom_split_eq box27719_5_gram0_run box27719_5_gram0_left_eq box27719_5_gram0_right_eq box27719_5_gram1_checked box27719_5_gram8_checked

def box27719_5 : CoherenceTree 12 := .box box27719_5_gram0

theorem box27719_5_checked : box27719_5.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27719_5_gram0)
    box27719_5_start_eq box27719_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
