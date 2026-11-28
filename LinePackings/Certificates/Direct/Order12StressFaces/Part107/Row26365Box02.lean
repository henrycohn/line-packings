module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.box26365_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.box26365_2_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.box26365_2_gram46

/-! # Gram checks for row 26365 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_2_gram1 : Tree 12 := .split 0 0x0 2 4 (-110917998122334) box26365_2_gram2 box26365_2_gram29
private theorem box26365_2_gram1_checked : box26365_2_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram1_run box26365_2_gram1_left_eq box26365_2_gram1_right_eq box26365_2_gram2_checked box26365_2_gram29_checked

def box26365_2_gram0 : Tree 12 := .split 7 0x9043b38260815261806185312160 2 9 (-110324860391599) box26365_2_gram1 box26365_2_gram46
private theorem box26365_2_gram0_checked : box26365_2_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_start = true :=
  Tree.checkToFrom_split_eq box26365_2_gram0_run box26365_2_gram0_left_eq box26365_2_gram0_right_eq box26365_2_gram1_checked box26365_2_gram46_checked

def box26365_2 : CoherenceTree 12 := .box box26365_2_gram0

theorem box26365_2_checked : box26365_2.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26365_2_gram0)
    box26365_2_start_eq box26365_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
