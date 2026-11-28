module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.box27702_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.box27702_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.box27702_13_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.box27702_13_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.box27702_13_gram98

/-! # Gram checks for row 27702 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_13_gram53 : Tree 12 := .split 1 0xb041 3 11 (-90201813583071) box27702_13_gram54 box27702_13_gram81
private theorem box27702_13_gram53_checked : box27702_13_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram53_run box27702_13_gram53_left_eq box27702_13_gram53_right_eq box27702_13_gram54_checked box27702_13_gram81_checked

def box27702_13_gram33 : Tree 12 := .split 3 0x849343b998b3 1 11 (67288500582735) box27702_13_gram34 box27702_13_gram53
private theorem box27702_13_gram33_checked : box27702_13_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram33_run box27702_13_gram33_left_eq box27702_13_gram33_right_eq box27702_13_gram34_checked box27702_13_gram53_checked

def box27702_13_gram1 : Tree 12 := .split 0 0x0 3 11 (-129787871000572) box27702_13_gram2 box27702_13_gram33
private theorem box27702_13_gram1_checked : box27702_13_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram1_run box27702_13_gram1_left_eq box27702_13_gram1_right_eq box27702_13_gram2_checked box27702_13_gram33_checked

def box27702_13_gram0 : Tree 12 := .split 10 0xb2962130321092b6b2962130321092b6b296b041 1 11 (106894709063143) box27702_13_gram1 box27702_13_gram98
private theorem box27702_13_gram0_checked : box27702_13_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_start = true :=
  Tree.checkToFrom_split_eq box27702_13_gram0_run box27702_13_gram0_left_eq box27702_13_gram0_right_eq box27702_13_gram1_checked box27702_13_gram98_checked

def box27702_13 : CoherenceTree 12 := .box box27702_13_gram0

theorem box27702_13_checked : box27702_13.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27702_13_gram0)
    box27702_13_start_eq box27702_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
