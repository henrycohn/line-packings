module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box04.box30373_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box04.box30373_4_gram8

/-! # Gram checks for row 30373 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_4_gram0 : Tree 12 := .split 3 0x95739273a072 0 9 (118730157685296) box30373_4_gram1 box30373_4_gram8
private theorem box30373_4_gram0_checked : box30373_4_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_start = true :=
  Tree.checkToFrom_split_eq box30373_4_gram0_run box30373_4_gram0_left_eq box30373_4_gram0_right_eq box30373_4_gram1_checked box30373_4_gram8_checked

def box30373_4 : CoherenceTree 12 := .box box30373_4_gram0

theorem box30373_4_checked : box30373_4.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30373_4_gram0)
    box30373_4_start_eq box30373_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
