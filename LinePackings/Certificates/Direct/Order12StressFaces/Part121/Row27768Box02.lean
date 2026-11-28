module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box02.box27768_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box02.box27768_2_gram20

/-! # Gram checks for row 27768 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_2_gram0 : Tree 12 := .split 6 0x21303210213084a7926487a1 0 5 (112690954108126) box27768_2_gram1 box27768_2_gram20
private theorem box27768_2_gram0_checked : box27768_2_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_start = true :=
  Tree.checkToFrom_split_eq box27768_2_gram0_run box27768_2_gram0_left_eq box27768_2_gram0_right_eq box27768_2_gram1_checked box27768_2_gram20_checked

def box27768_2 : CoherenceTree 12 := .box box27768_2_gram0

theorem box27768_2_checked : box27768_2.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27768_2_gram0)
    box27768_2_start_eq box27768_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
