module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box05.box27823_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box05.box27823_5_gram18

/-! # Gram checks for row 27823 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_5_gram0 : Tree 12 := .split 8 0x215092b5b195b352b152827150219140 3 11 (-100337879047749) box27823_5_gram1 box27823_5_gram18
private theorem box27823_5_gram0_checked : box27823_5_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_start = true :=
  Tree.checkToFrom_split_eq box27823_5_gram0_run box27823_5_gram0_left_eq box27823_5_gram0_right_eq box27823_5_gram1_checked box27823_5_gram18_checked

def box27823_5 : CoherenceTree 12 := .box box27823_5_gram0

theorem box27823_5_checked : box27823_5.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27823_5_gram0)
    box27823_5_start_eq box27823_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
