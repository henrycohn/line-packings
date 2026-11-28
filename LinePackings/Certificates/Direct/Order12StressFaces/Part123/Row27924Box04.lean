module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box04.box27924_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box04.box27924_4_gram16

/-! # Gram checks for row 27924 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_4_gram0 : Tree 12 := .split 5 0x3210a0412150a184b093 1 7 (-111770001300544) box27924_4_gram1 box27924_4_gram16
private theorem box27924_4_gram0_checked : box27924_4_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_start = true :=
  Tree.checkToFrom_split_eq box27924_4_gram0_run box27924_4_gram0_left_eq box27924_4_gram0_right_eq box27924_4_gram1_checked box27924_4_gram16_checked

def box27924_4 : CoherenceTree 12 := .box box27924_4_gram0

theorem box27924_4_checked : box27924_4.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27924_4_gram0)
    box27924_4_start_eq box27924_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
