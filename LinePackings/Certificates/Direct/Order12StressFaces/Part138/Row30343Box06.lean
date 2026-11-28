module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box06.box30343_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box06.box30343_6_gram16

/-! # Gram checks for row 30343 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_6_gram0 : Tree 12 := .split 14 0xb15454b174ba64a86398ba86a986a9b4a1b471b4b154719354b17230 1 7 (-75588015448545) box30343_6_gram1 box30343_6_gram16
private theorem box30343_6_gram0_checked : box30343_6_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_start = true :=
  Tree.checkToFrom_split_eq box30343_6_gram0_run box30343_6_gram0_left_eq box30343_6_gram0_right_eq box30343_6_gram1_checked box30343_6_gram16_checked

def box30343_6 : CoherenceTree 12 := .box box30343_6_gram0

theorem box30343_6_checked : box30343_6.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30343_6_gram0)
    box30343_6_start_eq box30343_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
