module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.box27758_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.box27758_1_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.box27758_1_gram40

/-! # Gram checks for row 27758 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_1_gram18 : Tree 12 := .split 0 0x0 1 9 (124929373640300) box27758_1_gram19 box27758_1_gram40
private theorem box27758_1_gram18_checked : box27758_1_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram18_run box27758_1_gram18_left_eq box27758_1_gram18_right_eq box27758_1_gram19_checked box27758_1_gram40_checked

def box27758_1_gram0 : Tree 12 := .split 6 0x321021303210b39891538531 4 6 (-112005162850217) box27758_1_gram1 box27758_1_gram18
private theorem box27758_1_gram0_checked : box27758_1_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_start = true :=
  Tree.checkToFrom_split_eq box27758_1_gram0_run box27758_1_gram0_left_eq box27758_1_gram0_right_eq box27758_1_gram1_checked box27758_1_gram18_checked

def box27758_1 : CoherenceTree 12 := .box box27758_1_gram0

theorem box27758_1_checked : box27758_1.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27758_1_gram0)
    box27758_1_start_eq box27758_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
