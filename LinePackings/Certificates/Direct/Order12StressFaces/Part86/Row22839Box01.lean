module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box01.box22839_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box01.box22839_1_gram16

/-! # Gram checks for row 22839 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_1_gram0 : Tree 12 := .split 11 0x98a321303210b8a9a398b9a698a32153857185316490 4 5 (112005162850217) box22839_1_gram1 box22839_1_gram16
private theorem box22839_1_gram0_checked : box22839_1_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_start = true :=
  Tree.checkToFrom_split_eq box22839_1_gram0_run box22839_1_gram0_left_eq box22839_1_gram0_right_eq box22839_1_gram1_checked box22839_1_gram16_checked

def box22839_1 : CoherenceTree 12 := .box box22839_1_gram0

theorem box22839_1_checked : box22839_1.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box22839_1_gram0)
    box22839_1_start_eq box22839_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
