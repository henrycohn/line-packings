module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box01.box23830_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box01.box23830_1_gram16

/-! # Gram checks for row 23830 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_1_gram0 : Tree 12 := .split 12 0x213071833210738561942153439132516490914021303210 1 11 (109603744591009) box23830_1_gram1 box23830_1_gram16
private theorem box23830_1_gram0_checked : box23830_1_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_start = true :=
  Tree.checkToFrom_split_eq box23830_1_gram0_run box23830_1_gram0_left_eq box23830_1_gram0_right_eq box23830_1_gram1_checked box23830_1_gram16_checked

def box23830_1 : CoherenceTree 12 := .box box23830_1_gram0

theorem box23830_1_checked : box23830_1.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box23830_1_gram0)
    box23830_1_start_eq box23830_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
