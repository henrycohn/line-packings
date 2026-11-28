module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box13.box26076_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box13.box26076_13_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box13.box26076_13_gram16

/-! # Gram checks for row 26076 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26076_13_gram6 : Tree 12 := .split 0 0x0 0 9 (55194638474759) box26076_13_gram7 box26076_13_gram16
private theorem box26076_13_gram6_checked : box26076_13_gram6.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26076_13_gram6_run box26076_13_gram6_left_eq box26076_13_gram6_right_eq box26076_13_gram7_checked box26076_13_gram16_checked

def box26076_13_gram0 : Tree 12 := .split 5 0x2180429795a3ba538471 0 7 (179976720633531) box26076_13_gram1 box26076_13_gram6
private theorem box26076_13_gram0_checked : box26076_13_gram0.checkToFrom row26076Orientation.signs (fun _ => false) box26076_13_start = true :=
  Tree.checkToFrom_split_eq box26076_13_gram0_run box26076_13_gram0_left_eq box26076_13_gram0_right_eq box26076_13_gram1_checked box26076_13_gram6_checked

def box26076_13 : CoherenceTree 12 := .box box26076_13_gram0

theorem box26076_13_checked : box26076_13.withAngles row26076Pattern row26076Orientation.signs row26076Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26076Pattern) (s := row26076Orientation.signs) (cuts := row26076Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26076_13_gram0)
    box26076_13_start_eq box26076_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
