module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.box27823_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.box27823_14_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.box27823_14_gram56

/-! # Gram checks for row 27823 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_14_gram22 : Tree 12 := .split 2 0xa3b898b3 1 11 (105463878393109) box27823_14_gram23 box27823_14_gram56
private theorem box27823_14_gram22_checked : box27823_14_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram22_run box27823_14_gram22_left_eq box27823_14_gram22_right_eq box27823_14_gram23_checked box27823_14_gram56_checked

def box27823_14_gram0 : Tree 12 := .split 7 0xb1a861a892b5a265b352b152b052 3 11 (-95823737067912) box27823_14_gram1 box27823_14_gram22
private theorem box27823_14_gram0_checked : box27823_14_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_start = true :=
  Tree.checkToFrom_split_eq box27823_14_gram0_run box27823_14_gram0_left_eq box27823_14_gram0_right_eq box27823_14_gram1_checked box27823_14_gram22_checked

def box27823_14 : CoherenceTree 12 := .box box27823_14_gram0

theorem box27823_14_checked : box27823_14.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27823_14_gram0)
    box27823_14_start_eq box27823_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
