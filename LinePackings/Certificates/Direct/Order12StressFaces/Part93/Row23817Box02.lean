module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box02.box23817_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box02.box23817_2_gram6

/-! # Gram checks for row 23817 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_2_gram0 : Tree 12 := .split 1 0xb062 0 7 (129283228451212) box23817_2_gram1 box23817_2_gram6
private theorem box23817_2_gram0_checked : box23817_2_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_start = true :=
  Tree.checkToFrom_split_eq box23817_2_gram0_run box23817_2_gram0_left_eq box23817_2_gram0_right_eq box23817_2_gram1_checked box23817_2_gram6_checked

def box23817_2 : CoherenceTree 12 := .box box23817_2_gram0

theorem box23817_2_checked : box23817_2.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box23817_2_gram0)
    box23817_2_start_eq box23817_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
