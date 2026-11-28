module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.box27823_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.box27823_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.box27823_13_gram56

/-! # Gram checks for row 27823 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27823_13_gram22 : Tree 12 := .split 2 0xa3b898b3 1 11 (105369267758398) box27823_13_gram23 box27823_13_gram56
private theorem box27823_13_gram22_checked : box27823_13_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram22_run box27823_13_gram22_left_eq box27823_13_gram22_right_eq box27823_13_gram23_checked box27823_13_gram56_checked

def box27823_13_gram0 : Tree 12 := .split 7 0xb1a861a892b5b352b152b0529140 3 11 (-96455493595635) box27823_13_gram1 box27823_13_gram22
private theorem box27823_13_gram0_checked : box27823_13_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_start = true :=
  Tree.checkToFrom_split_eq box27823_13_gram0_run box27823_13_gram0_left_eq box27823_13_gram0_right_eq box27823_13_gram1_checked box27823_13_gram22_checked

def box27823_13 : CoherenceTree 12 := .box box27823_13_gram0

theorem box27823_13_checked : box27823_13.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27823_13_gram0)
    box27823_13_start_eq box27823_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
