module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box02.box27773_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box02.box27773_2_gram18

/-! # Gram checks for row 27773 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_2_gram0 : Tree 12 := .split 2 0xa7812130 0 5 (112690954108126) box27773_2_gram1 box27773_2_gram18
private theorem box27773_2_gram0_checked : box27773_2_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_start = true :=
  Tree.checkToFrom_split_eq box27773_2_gram0_run box27773_2_gram0_left_eq box27773_2_gram0_right_eq box27773_2_gram1_checked box27773_2_gram18_checked

def box27773_2 : CoherenceTree 12 := .box box27773_2_gram0

theorem box27773_2_checked : box27773_2.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27773_2_gram0)
    box27773_2_start_eq box27773_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
