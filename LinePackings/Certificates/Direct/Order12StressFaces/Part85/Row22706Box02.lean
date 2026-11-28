module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box02.box22706_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box02.box22706_2_gram16

/-! # Gram checks for row 22706 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_2_gram0 : Tree 12 := .split 7 0x2153857185316490439021303210 4 5 (112690954108126) box22706_2_gram1 box22706_2_gram16
private theorem box22706_2_gram0_checked : box22706_2_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_start = true :=
  Tree.checkToFrom_split_eq box22706_2_gram0_run box22706_2_gram0_left_eq box22706_2_gram0_right_eq box22706_2_gram1_checked box22706_2_gram16_checked

def box22706_2 : CoherenceTree 12 := .box box22706_2_gram0

theorem box22706_2_checked : box22706_2.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box22706_2_gram0)
    box22706_2_start_eq box22706_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
