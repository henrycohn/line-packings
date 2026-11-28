module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box04.box23830_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box04.box23830_4_gram28

/-! # Gram checks for row 23830 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_4_gram0 : Tree 12 := .split 7 0x4391805150212130321061942153 1 11 (111770001300543) box23830_4_gram1 box23830_4_gram28
private theorem box23830_4_gram0_checked : box23830_4_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_start = true :=
  Tree.checkToFrom_split_eq box23830_4_gram0_run box23830_4_gram0_left_eq box23830_4_gram0_right_eq box23830_4_gram1_checked box23830_4_gram28_checked

def box23830_4 : CoherenceTree 12 := .box box23830_4_gram0

theorem box23830_4_checked : box23830_4.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23830_4_gram0)
    box23830_4_start_eq box23830_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
