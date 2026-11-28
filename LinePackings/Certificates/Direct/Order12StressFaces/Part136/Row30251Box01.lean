module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.box30251_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.box30251_1_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.box30251_1_gram58

/-! # Gram checks for row 30251 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30251_1_gram1 : Tree 12 := .split 2 0xa0522150 3 5 (-109603744591010) box30251_1_gram2 box30251_1_gram9
private theorem box30251_1_gram1_checked : box30251_1_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram1_run box30251_1_gram1_left_eq box30251_1_gram1_right_eq box30251_1_gram2_checked box30251_1_gram9_checked

def box30251_1_gram0 : Tree 12 := .split 5 0xa6526582826565823180 0 5 (109603744591009) box30251_1_gram1 box30251_1_gram58
private theorem box30251_1_gram0_checked : box30251_1_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_start = true :=
  Tree.checkToFrom_split_eq box30251_1_gram0_run box30251_1_gram0_left_eq box30251_1_gram0_right_eq box30251_1_gram1_checked box30251_1_gram58_checked

def box30251_1 : CoherenceTree 12 := .box box30251_1_gram0

theorem box30251_1_checked : box30251_1.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30251_1_gram0)
    box30251_1_start_eq box30251_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
