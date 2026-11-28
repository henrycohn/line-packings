module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box06.box27823_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box06.box27823_6_gram20

/-! # Gram checks for row 27823 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_6_gram0 : Tree 12 := .split 9 0xb1a892b59753b352b1528271502121509140 3 11 (-99960511574776) box27823_6_gram1 box27823_6_gram20
private theorem box27823_6_gram0_checked : box27823_6_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_start = true :=
  Tree.checkToFrom_split_eq box27823_6_gram0_run box27823_6_gram0_left_eq box27823_6_gram0_right_eq box27823_6_gram1_checked box27823_6_gram20_checked

def box27823_6 : CoherenceTree 12 := .box box27823_6_gram0

theorem box27823_6_checked : box27823_6.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27823_6_gram0)
    box27823_6_start_eq box27823_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
