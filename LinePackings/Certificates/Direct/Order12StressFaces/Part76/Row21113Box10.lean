module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.box21113_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.box21113_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.box21113_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.box21113_10_gram10

/-! # Gram checks for row 21113 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21113_10_gram3 : Tree 12 := .split 11 0x60527032654363406052654363405410532150213210 1 2 (80769872247061) box21113_10_gram4 box21113_10_gram7
private theorem box21113_10_gram3_checked : box21113_10_gram3.checkToFrom row21113Orientation.signs (fun _ => false) box21113_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box21113_10_gram3_run box21113_10_gram3_left_eq box21113_10_gram3_right_eq box21113_10_gram4_checked box21113_10_gram7_checked

def box21113_10_gram1 : Tree 12 := .split 0 0x0 1 2 (73336792297667) box21113_10_gram2 box21113_10_gram3
private theorem box21113_10_gram1_checked : box21113_10_gram1.checkToFrom row21113Orientation.signs (fun _ => false) box21113_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box21113_10_gram1_run box21113_10_gram1_left_eq box21113_10_gram1_right_eq box21113_10_gram2_checked box21113_10_gram3_checked

def box21113_10_gram0 : Tree 12 := .split 2 0x54206310 1 2 (88202952196456) box21113_10_gram1 box21113_10_gram10
private theorem box21113_10_gram0_checked : box21113_10_gram0.checkToFrom row21113Orientation.signs (fun _ => false) box21113_10_start = true :=
  Tree.checkToFrom_split_eq box21113_10_gram0_run box21113_10_gram0_left_eq box21113_10_gram0_right_eq box21113_10_gram1_checked box21113_10_gram10_checked

def box21113_10 : CoherenceTree 12 := .box box21113_10_gram0

theorem box21113_10_checked : box21113_10.withAngles row21113Pattern row21113Orientation.signs row21113Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21113Pattern) (s := row21113Orientation.signs) (cuts := row21113Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21113_10_gram0)
    box21113_10_start_eq box21113_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
