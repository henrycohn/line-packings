module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.box11439_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.box11439_2_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.box11439_2_gram56

/-! # Gram checks for row 11439 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_2_gram1 : Tree 12 := .split 0 0x0 3 10 (-110324860391599) box11439_2_gram2 box11439_2_gram39
private theorem box11439_2_gram1_checked : box11439_2_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram1_run box11439_2_gram1_left_eq box11439_2_gram1_right_eq box11439_2_gram2_checked box11439_2_gram39_checked

def box11439_2_gram0 : Tree 12 := .split 5 0x21304253637240313270 0 5 (110324860391599) box11439_2_gram1 box11439_2_gram56
private theorem box11439_2_gram0_checked : box11439_2_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_start = true :=
  Tree.checkToFrom_split_eq box11439_2_gram0_run box11439_2_gram0_left_eq box11439_2_gram0_right_eq box11439_2_gram1_checked box11439_2_gram56_checked

def box11439_2 : CoherenceTree 12 := .box box11439_2_gram0

theorem box11439_2_checked : box11439_2.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11439_2_gram0)
    box11439_2_start_eq box11439_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
