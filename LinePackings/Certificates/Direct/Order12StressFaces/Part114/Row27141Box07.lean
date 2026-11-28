module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box07.box27141_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box07.box27141_7_gram18

/-! # Gram checks for row 27141 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27141_7_gram0 : Tree 12 := .split 10 0x2130321042a6a04376a298b1b041904121303210 1 6 (116139792878994) box27141_7_gram1 box27141_7_gram18
private theorem box27141_7_gram0_checked : box27141_7_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_start = true :=
  Tree.checkToFrom_split_eq box27141_7_gram0_run box27141_7_gram0_left_eq box27141_7_gram0_right_eq box27141_7_gram1_checked box27141_7_gram18_checked

def box27141_7 : CoherenceTree 12 := .box box27141_7_gram0

theorem box27141_7_checked : box27141_7.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27141_7_gram0)
    box27141_7_start_eq box27141_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
