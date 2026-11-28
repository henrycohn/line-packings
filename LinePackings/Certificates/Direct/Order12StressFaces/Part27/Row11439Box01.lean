module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.box11439_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.box11439_1_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.box11439_1_gram58

/-! # Gram checks for row 11439 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_1_gram1 : Tree 12 := .split 1 0xa052 3 10 (-109603744591010) box11439_1_gram2 box11439_1_gram39
private theorem box11439_1_gram1_checked : box11439_1_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram1_run box11439_1_gram1_left_eq box11439_1_gram1_right_eq box11439_1_gram2_checked box11439_1_gram39_checked

def box11439_1_gram0 : Tree 12 := .split 4 0x2130637240313270 0 5 (109603744591009) box11439_1_gram1 box11439_1_gram58
private theorem box11439_1_gram0_checked : box11439_1_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_start = true :=
  Tree.checkToFrom_split_eq box11439_1_gram0_run box11439_1_gram0_left_eq box11439_1_gram0_right_eq box11439_1_gram1_checked box11439_1_gram58_checked

def box11439_1 : CoherenceTree 12 := .box box11439_1_gram0

theorem box11439_1_checked : box11439_1.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11439_1_gram0)
    box11439_1_start_eq box11439_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
