module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.box27702_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.box27702_10_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.box27702_10_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.box27702_10_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.box27702_10_gram92

/-! # Gram checks for row 27702 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_10_gram49 : Tree 12 := .split 1 0xb041 3 11 (-88190367631730) box27702_10_gram50 box27702_10_gram79
private theorem box27702_10_gram49_checked : box27702_10_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram49_run box27702_10_gram49_left_eq box27702_10_gram49_right_eq box27702_10_gram50_checked box27702_10_gram79_checked

def box27702_10_gram35 : Tree 12 := .split 3 0x849343b998b3 1 11 (65430820567061) box27702_10_gram36 box27702_10_gram49
private theorem box27702_10_gram35_checked : box27702_10_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram35_run box27702_10_gram35_left_eq box27702_10_gram35_right_eq box27702_10_gram36_checked box27702_10_gram49_checked

def box27702_10_gram1 : Tree 12 := .split 0 0x0 3 11 (-128077471126078) box27702_10_gram2 box27702_10_gram35
private theorem box27702_10_gram1_checked : box27702_10_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram1_run box27702_10_gram1_left_eq box27702_10_gram1_right_eq box27702_10_gram2_checked box27702_10_gram35_checked

def box27702_10_gram0 : Tree 12 := .split 10 0xb29692b6b2962130321092b6b29692b6b296b041 1 11 (106455922269873) box27702_10_gram1 box27702_10_gram92
private theorem box27702_10_gram0_checked : box27702_10_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_start = true :=
  Tree.checkToFrom_split_eq box27702_10_gram0_run box27702_10_gram0_left_eq box27702_10_gram0_right_eq box27702_10_gram1_checked box27702_10_gram92_checked

def box27702_10 : CoherenceTree 12 := .box box27702_10_gram0

theorem box27702_10_checked : box27702_10.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27702_10_gram0)
    box27702_10_start_eq box27702_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
