module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box00.box23830_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box00.box23830_0_gram16

/-! # Gram checks for row 23830 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_0_gram0 : Tree 12 := .split 15 0x215321303210215321303210718321532130321073856194215364904390 1 11 (108883598559678) box23830_0_gram1 box23830_0_gram16
private theorem box23830_0_gram0_checked : box23830_0_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_start = true :=
  Tree.checkToFrom_split_eq box23830_0_gram0_run box23830_0_gram0_left_eq box23830_0_gram0_right_eq box23830_0_gram1_checked box23830_0_gram16_checked

def box23830_0 : CoherenceTree 12 := .box box23830_0_gram0

theorem box23830_0_checked : box23830_0.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box23830_0_gram0)
    box23830_0_start_eq box23830_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
