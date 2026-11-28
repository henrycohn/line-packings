module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box02.box27823_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box02.box27823_2_gram18

/-! # Gram checks for row 27823 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_2_gram0 : Tree 12 := .split 10 0x321021505021b1a892b59753b352b15261529140 3 11 (-101297902790810) box27823_2_gram1 box27823_2_gram18
private theorem box27823_2_gram0_checked : box27823_2_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_start = true :=
  Tree.checkToFrom_split_eq box27823_2_gram0_run box27823_2_gram0_left_eq box27823_2_gram0_right_eq box27823_2_gram1_checked box27823_2_gram18_checked

def box27823_2 : CoherenceTree 12 := .box box27823_2_gram0

theorem box27823_2_checked : box27823_2.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27823_2_gram0)
    box27823_2_start_eq box27823_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
