module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box05.box30343_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box05.box30343_5_gram16

/-! # Gram checks for row 30343 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_5_gram0 : Tree 12 := .split 11 0x54b1b15454b174ba6398ba8671b4b154719354b17230 1 7 (-74029172487655) box30343_5_gram1 box30343_5_gram16
private theorem box30343_5_gram0_checked : box30343_5_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_start = true :=
  Tree.checkToFrom_split_eq box30343_5_gram0_run box30343_5_gram0_left_eq box30343_5_gram0_right_eq box30343_5_gram1_checked box30343_5_gram16_checked

def box30343_5 : CoherenceTree 12 := .box box30343_5_gram0

theorem box30343_5_checked : box30343_5.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30343_5_gram0)
    box30343_5_start_eq box30343_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
