module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box01.box29424_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box01.box29424_1_gram6

/-! # Gram checks for row 29424 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_1_gram0 : Tree 12 := .split 3 0x762171407130 0 8 (112005162850217) box29424_1_gram1 box29424_1_gram6
private theorem box29424_1_gram0_checked : box29424_1_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_start = true :=
  Tree.checkToFrom_split_eq box29424_1_gram0_run box29424_1_gram0_left_eq box29424_1_gram0_right_eq box29424_1_gram1_checked box29424_1_gram6_checked

def box29424_1 : CoherenceTree 12 := .box box29424_1_gram0

theorem box29424_1_checked : box29424_1.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box29424_1_gram0)
    box29424_1_start_eq box29424_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
