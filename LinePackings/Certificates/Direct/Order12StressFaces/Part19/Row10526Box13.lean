module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box13.box10526_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box13.box10526_13_gram6

/-! # Gram checks for row 10526 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10526_13_gram0 : Tree 12 := .split 3 0x2130a0833260 4 7 (-115210183657350) box10526_13_gram1 box10526_13_gram6
private theorem box10526_13_gram0_checked : box10526_13_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_13_start = true :=
  Tree.checkToFrom_split_eq box10526_13_gram0_run box10526_13_gram0_left_eq box10526_13_gram0_right_eq box10526_13_gram1_checked box10526_13_gram6_checked

def box10526_13 : CoherenceTree 12 := .box box10526_13_gram0

theorem box10526_13_checked : box10526_13.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10526_13_gram0)
    box10526_13_start_eq box10526_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
