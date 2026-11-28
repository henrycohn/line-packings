module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01.box23817_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01.box23817_1_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01.box23817_1_gram24

/-! # Gram checks for row 23817 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_1_gram6 : Tree 12 := .split 4 0x2130321021303210 0 7 (166580292833653) box23817_1_gram7 box23817_1_gram24
private theorem box23817_1_gram6_checked : box23817_1_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_1_gram6_run box23817_1_gram6_left_eq box23817_1_gram6_right_eq box23817_1_gram7_checked box23817_1_gram24_checked

def box23817_1_gram0 : Tree 12 := .split 2 0xb0622160 0 7 (128633830714927) box23817_1_gram1 box23817_1_gram6
private theorem box23817_1_gram0_checked : box23817_1_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_start = true :=
  Tree.checkToFrom_split_eq box23817_1_gram0_run box23817_1_gram0_left_eq box23817_1_gram0_right_eq box23817_1_gram1_checked box23817_1_gram6_checked

def box23817_1 : CoherenceTree 12 := .box box23817_1_gram0

theorem box23817_1_checked : box23817_1.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box23817_1_gram0)
    box23817_1_start_eq box23817_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
