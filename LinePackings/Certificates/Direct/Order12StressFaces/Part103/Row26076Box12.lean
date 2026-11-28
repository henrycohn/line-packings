module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box12.box26076_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box12.box26076_12_gram6

/-! # Gram checks for row 26076 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26076_12_gram0 : Tree 12 := .split 4 0x429795a3ba538471 0 7 (179604505205277) box26076_12_gram1 box26076_12_gram6
private theorem box26076_12_gram0_checked : box26076_12_gram0.checkToFrom row26076Orientation.signs (fun _ => false) box26076_12_start = true :=
  Tree.checkToFrom_split_eq box26076_12_gram0_run box26076_12_gram0_left_eq box26076_12_gram0_right_eq box26076_12_gram1_checked box26076_12_gram6_checked

def box26076_12 : CoherenceTree 12 := .box box26076_12_gram0

theorem box26076_12_checked : box26076_12.withAngles row26076Pattern row26076Orientation.signs row26076Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26076Pattern) (s := row26076Orientation.signs) (cuts := row26076Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26076_12_gram0)
    box26076_12_start_eq box26076_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
