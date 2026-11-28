module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.box30498_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.box30498_1_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.box30498_1_gram46

/-! # Gram checks for row 30498 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_1_gram10 : Tree 12 := .split 0 0x0 5 10 (101807177052907) box30498_1_gram11 box30498_1_gram46
private theorem box30498_1_gram10_checked : box30498_1_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram10_run box30498_1_gram10_left_eq box30498_1_gram10_right_eq box30498_1_gram11_checked box30498_1_gram46_checked

def box30498_1_gram0 : Tree 12 := .split 2 0x54979574 2 10 (-109603744591010) box30498_1_gram1 box30498_1_gram10
private theorem box30498_1_gram0_checked : box30498_1_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_start = true :=
  Tree.checkToFrom_split_eq box30498_1_gram0_run box30498_1_gram0_left_eq box30498_1_gram0_right_eq box30498_1_gram1_checked box30498_1_gram10_checked

def box30498_1 : CoherenceTree 12 := .box box30498_1_gram0

theorem box30498_1_checked : box30498_1.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30498_1_gram0)
    box30498_1_start_eq box30498_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
