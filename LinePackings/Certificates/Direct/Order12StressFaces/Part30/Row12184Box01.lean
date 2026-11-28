module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01.box12184_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01.box12184_1_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01.box12184_1_gram18

/-! # Gram checks for row 12184 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_1_gram6 : Tree 12 := .split 3 0xa05260525120 0 7 (112005162850217) box12184_1_gram7 box12184_1_gram18
private theorem box12184_1_gram6_checked : box12184_1_gram6.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram6_run box12184_1_gram6_left_eq box12184_1_gram6_right_eq box12184_1_gram7_checked box12184_1_gram18_checked

def box12184_1_gram0 : Tree 12 := .split 12 0x321065b22130321086b953a782b6a2b5b26587a321303210 0 5 (109603744591009) box12184_1_gram1 box12184_1_gram6
private theorem box12184_1_gram0_checked : box12184_1_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_start = true :=
  Tree.checkToFrom_split_eq box12184_1_gram0_run box12184_1_gram0_left_eq box12184_1_gram0_right_eq box12184_1_gram1_checked box12184_1_gram6_checked

def box12184_1 : CoherenceTree 12 := .box box12184_1_gram0

theorem box12184_1_checked : box12184_1.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12184_1_gram0)
    box12184_1_start_eq box12184_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
