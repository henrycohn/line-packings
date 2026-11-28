module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box04.box30343_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box04.box30343_4_gram16

/-! # Gram checks for row 30343 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_4_gram0 : Tree 12 := .split 12 0x54b1b154719354b174ba6398ba86a9b471b4b15454b17230 1 7 (-73256305041346) box30343_4_gram1 box30343_4_gram16
private theorem box30343_4_gram0_checked : box30343_4_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_start = true :=
  Tree.checkToFrom_split_eq box30343_4_gram0_run box30343_4_gram0_left_eq box30343_4_gram0_right_eq box30343_4_gram1_checked box30343_4_gram16_checked

def box30343_4 : CoherenceTree 12 := .box box30343_4_gram0

theorem box30343_4_checked : box30343_4.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30343_4_gram0)
    box30343_4_start_eq box30343_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
