module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.box27823_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.box27823_15_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.box27823_15_gram58

/-! # Gram checks for row 27823 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_15_gram22 : Tree 12 := .split 3 0xa3b863b898b3 1 11 (105555312960074) box27823_15_gram23 box27823_15_gram58
private theorem box27823_15_gram22_checked : box27823_15_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram22_run box27823_15_gram22_left_eq box27823_15_gram22_right_eq box27823_15_gram23_checked box27823_15_gram58_checked

def box27823_15_gram0 : Tree 12 := .split 5 0xb1a861a8b352b152b052 3 11 (-95157150744309) box27823_15_gram1 box27823_15_gram22
private theorem box27823_15_gram0_checked : box27823_15_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_start = true :=
  Tree.checkToFrom_split_eq box27823_15_gram0_run box27823_15_gram0_left_eq box27823_15_gram0_right_eq box27823_15_gram1_checked box27823_15_gram22_checked

def box27823_15 : CoherenceTree 12 := .box box27823_15_gram0

theorem box27823_15_checked : box27823_15.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27823_15_gram0)
    box27823_15_start_eq box27823_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
