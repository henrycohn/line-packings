module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.box27689_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.box27689_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.box27689_10_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.box27689_10_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.box27689_10_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.box27689_10_gram82

/-! # Gram checks for row 27689 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_10_gram4 : Tree 12 := .split 1 0x8271 3 7 (73411554828950) box27689_10_gram5 box27689_10_gram24
private theorem box27689_10_gram4_checked : box27689_10_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram4_run box27689_10_gram4_left_eq box27689_10_gram4_right_eq box27689_10_gram5_checked box27689_10_gram24_checked

def box27689_10_gram31 : Tree 12 := .split 1 0x9174 3 7 (73411554828950) box27689_10_gram32 box27689_10_gram57
private theorem box27689_10_gram31_checked : box27689_10_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram31_run box27689_10_gram31_left_eq box27689_10_gram31_right_eq box27689_10_gram32_checked box27689_10_gram57_checked

def box27689_10_gram3 : Tree 12 := .split 0 0x0 1 7 (-69685450903132) box27689_10_gram4 box27689_10_gram31
private theorem box27689_10_gram3_checked : box27689_10_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram3_run box27689_10_gram3_left_eq box27689_10_gram3_right_eq box27689_10_gram4_checked box27689_10_gram31_checked

def box27689_10_gram2 : Tree 12 := .split 0 0x0 3 7 (118224929257558) box27689_10_gram3 box27689_10_gram82
private theorem box27689_10_gram2_checked : box27689_10_gram2.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram2_run box27689_10_gram2_left_eq box27689_10_gram2_right_eq box27689_10_gram3_checked box27689_10_gram82_checked

def box27689_10_gram0 : Tree 12 := .split 6 0x76b2b27697b476b264b74390 1 7 (-114965182942013) box27689_10_gram1 box27689_10_gram2
private theorem box27689_10_gram0_checked : box27689_10_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_start = true :=
  Tree.checkToFrom_split_eq box27689_10_gram0_run box27689_10_gram0_left_eq box27689_10_gram0_right_eq box27689_10_gram1_checked box27689_10_gram2_checked

def box27689_10 : CoherenceTree 12 := .box box27689_10_gram0

theorem box27689_10_checked : box27689_10.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27689_10_gram0)
    box27689_10_start_eq box27689_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
