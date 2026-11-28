module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box03.box30343_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box03.box30343_3_gram16

/-! # Gram checks for row 30343 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_3_gram0 : Tree 12 := .split 17 0x54b1b15454b1b15454b1b154719354b174bab6a86398b3974397ba86a9b471b47230 1 7 (-74569780661795) box30343_3_gram1 box30343_3_gram16
private theorem box30343_3_gram0_checked : box30343_3_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_start = true :=
  Tree.checkToFrom_split_eq box30343_3_gram0_run box30343_3_gram0_left_eq box30343_3_gram0_right_eq box30343_3_gram1_checked box30343_3_gram16_checked

def box30343_3 : CoherenceTree 12 := .box box30343_3_gram0

theorem box30343_3_checked : box30343_3.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30343_3_gram0)
    box30343_3_start_eq box30343_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
