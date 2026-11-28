module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box08.box27823_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box08.box27823_8_gram20

/-! # Gram checks for row 27823 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_8_gram0 : Tree 12 := .split 9 0xb1a861a892b5b352b152b052827121509140 3 11 (-99116330914926) box27823_8_gram1 box27823_8_gram20
private theorem box27823_8_gram0_checked : box27823_8_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_start = true :=
  Tree.checkToFrom_split_eq box27823_8_gram0_run box27823_8_gram0_left_eq box27823_8_gram0_right_eq box27823_8_gram1_checked box27823_8_gram20_checked

def box27823_8 : CoherenceTree 12 := .box box27823_8_gram0

theorem box27823_8_checked : box27823_8.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27823_8_gram0)
    box27823_8_start_eq box27823_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
