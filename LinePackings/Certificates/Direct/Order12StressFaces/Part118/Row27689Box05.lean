module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.box27689_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.box27689_5_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.box27689_5_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.box27689_5_gram60

/-! # Gram checks for row 27689 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_5_gram5 : Tree 12 := .split 0 0x0 1 7 (-65738790323292) box27689_5_gram6 box27689_5_gram31
private theorem box27689_5_gram5_checked : box27689_5_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram5_run box27689_5_gram5_left_eq box27689_5_gram5_right_eq box27689_5_gram6_checked box27689_5_gram31_checked

def box27689_5_gram4 : Tree 12 := .split 0 0x0 3 7 (114756288986714) box27689_5_gram5 box27689_5_gram60
private theorem box27689_5_gram4_checked : box27689_5_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram4_run box27689_5_gram4_left_eq box27689_5_gram4_right_eq box27689_5_gram5_checked box27689_5_gram60_checked

def box27689_5_gram0 : Tree 12 := .split 5 0x76b23210b27676b24390 1 7 (-112494026408898) box27689_5_gram1 box27689_5_gram4
private theorem box27689_5_gram0_checked : box27689_5_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_start = true :=
  Tree.checkToFrom_split_eq box27689_5_gram0_run box27689_5_gram0_left_eq box27689_5_gram0_right_eq box27689_5_gram1_checked box27689_5_gram4_checked

def box27689_5 : CoherenceTree 12 := .box box27689_5_gram0

theorem box27689_5_checked : box27689_5.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27689_5_gram0)
    box27689_5_start_eq box27689_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
