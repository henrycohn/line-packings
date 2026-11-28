module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box02.box6980_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box02.box6980_2_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box02.box6980_2_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box02.box6980_2_gram28

/-! # Gram checks for row 6980 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_2_gram3 : Tree 12 := .split 0 0x0 3 5 (-82582956958689) box6980_2_gram4 box6980_2_gram15
private theorem box6980_2_gram3_checked : box6980_2_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box6980_2_gram3_run box6980_2_gram3_left_eq box6980_2_gram3_right_eq box6980_2_gram4_checked box6980_2_gram15_checked

def box6980_2_gram2 : Tree 12 := .split 0 0x0 3 4 (110324860391599) box6980_2_gram3 box6980_2_gram28
private theorem box6980_2_gram2_checked : box6980_2_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_2_gram2_run box6980_2_gram2_left_eq box6980_2_gram2_right_eq box6980_2_gram3_checked box6980_2_gram28_checked

def box6980_2_gram0 : Tree 12 := .split 9 0x507282617261213032103261217072612130 1 5 (-43228553997040) box6980_2_gram1 box6980_2_gram2
private theorem box6980_2_gram0_checked : box6980_2_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_2_start = true :=
  Tree.checkToFrom_split_eq box6980_2_gram0_run box6980_2_gram0_left_eq box6980_2_gram0_right_eq box6980_2_gram1_checked box6980_2_gram2_checked

def box6980_2 : CoherenceTree 12 := .box box6980_2_gram0

theorem box6980_2_checked : box6980_2.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box6980_2_gram0)
    box6980_2_start_eq box6980_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
