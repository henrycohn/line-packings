module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box03.box23830_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box03.box23830_3_gram22

/-! # Gram checks for row 23830 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_3_gram0 : Tree 12 := .split 15 0x215321303210215321303210213032106194215343913251649021303210 1 11 (111046945961443) box23830_3_gram1 box23830_3_gram22
private theorem box23830_3_gram0_checked : box23830_3_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_start = true :=
  Tree.checkToFrom_split_eq box23830_3_gram0_run box23830_3_gram0_left_eq box23830_3_gram0_right_eq box23830_3_gram1_checked box23830_3_gram22_checked

def box23830_3 : CoherenceTree 12 := .box box23830_3_gram0

theorem box23830_3_checked : box23830_3.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box23830_3_gram0)
    box23830_3_start_eq box23830_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
