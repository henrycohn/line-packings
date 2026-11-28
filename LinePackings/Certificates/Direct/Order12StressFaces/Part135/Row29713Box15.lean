module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.box29713_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.box29713_15_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.box29713_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.box29713_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.box29713_15_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.box29713_15_gram40

/-! # Gram checks for row 29713 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29713_15_gram18 : Tree 12 := .split 0 0x0 1 10 (95368152781448) box29713_15_gram19 box29713_15_gram26
private theorem box29713_15_gram18_checked : box29713_15_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box29713_15_gram18_run box29713_15_gram18_left_eq box29713_15_gram18_right_eq box29713_15_gram19_checked box29713_15_gram26_checked

def box29713_15_gram17 : Tree 12 := .split 0 0x0 5 10 (-62245262900783) box29713_15_gram18 box29713_15_gram39
private theorem box29713_15_gram17_checked : box29713_15_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box29713_15_gram17_run box29713_15_gram17_left_eq box29713_15_gram17_right_eq box29713_15_gram18_checked box29713_15_gram39_checked

def box29713_15_gram13 : Tree 12 := .split 0 0x0 1 10 (74830063046596) box29713_15_gram14 box29713_15_gram17
private theorem box29713_15_gram13_checked : box29713_15_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_15_gram13_run box29713_15_gram13_left_eq box29713_15_gram13_right_eq box29713_15_gram14_checked box29713_15_gram17_checked

def box29713_15_gram1 : Tree 12 := .split 0 0x0 5 10 (-94614153847963) box29713_15_gram2 box29713_15_gram13
private theorem box29713_15_gram1_checked : box29713_15_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_15_gram1_run box29713_15_gram1_left_eq box29713_15_gram1_right_eq box29713_15_gram2_checked box29713_15_gram13_checked

def box29713_15_gram0 : Tree 12 := .split 4 0xb0a7a8645263a470 1 10 (115906242516301) box29713_15_gram1 box29713_15_gram40
private theorem box29713_15_gram0_checked : box29713_15_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_start = true :=
  Tree.checkToFrom_split_eq box29713_15_gram0_run box29713_15_gram0_left_eq box29713_15_gram0_right_eq box29713_15_gram1_checked box29713_15_gram40_checked

def box29713_15 : CoherenceTree 12 := .box box29713_15_gram0

theorem box29713_15_checked : box29713_15.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box29713_15_gram0)
    box29713_15_start_eq box29713_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
