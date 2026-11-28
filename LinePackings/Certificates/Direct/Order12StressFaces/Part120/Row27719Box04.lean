module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box04.box27719_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box04.box27719_4_gram6

/-! # Gram checks for row 27719 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27719_4_gram0 : Tree 12 := .split 13 0x21303210213032102130321021303210213052b663a5a953b041 0 6 (111770001300543) box27719_4_gram1 box27719_4_gram6
private theorem box27719_4_gram0_checked : box27719_4_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_start = true :=
  Tree.checkToFrom_split_eq box27719_4_gram0_run box27719_4_gram0_left_eq box27719_4_gram0_right_eq box27719_4_gram1_checked box27719_4_gram6_checked

def box27719_4 : CoherenceTree 12 := .box box27719_4_gram0

theorem box27719_4_checked : box27719_4.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27719_4_gram0)
    box27719_4_start_eq box27719_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
