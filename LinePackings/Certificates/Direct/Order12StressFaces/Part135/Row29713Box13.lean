module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.box29713_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.box29713_13_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.box29713_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.box29713_13_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.box29713_13_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.box29713_13_gram36

/-! # Gram checks for row 29713 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29713_13_gram16 : Tree 12 := .split 1 0xb6a5 1 10 (94777452432205) box29713_13_gram17 box29713_13_gram22
private theorem box29713_13_gram16_checked : box29713_13_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram16_run box29713_13_gram16_left_eq box29713_13_gram16_right_eq box29713_13_gram17_checked box29713_13_gram22_checked

def box29713_13_gram15 : Tree 12 := .split 0 0x0 5 10 (-61809713385787) box29713_13_gram16 box29713_13_gram35
private theorem box29713_13_gram15_checked : box29713_13_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram15_run box29713_13_gram15_left_eq box29713_13_gram15_right_eq box29713_13_gram16_checked box29713_13_gram35_checked

def box29713_13_gram13 : Tree 12 := .split 0 0x0 1 10 (73746222335493) box29713_13_gram14 box29713_13_gram15
private theorem box29713_13_gram13_checked : box29713_13_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram13_run box29713_13_gram13_left_eq box29713_13_gram13_right_eq box29713_13_gram14_checked box29713_13_gram15_checked

def box29713_13_gram1 : Tree 12 := .split 0 0x0 5 10 (-95937134669245) box29713_13_gram2 box29713_13_gram13
private theorem box29713_13_gram1_checked : box29713_13_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram1_run box29713_13_gram1_left_eq box29713_13_gram1_right_eq box29713_13_gram2_checked box29713_13_gram13_checked

def box29713_13_gram0 : Tree 12 := .split 5 0xb0a7a8645263b891a470 1 10 (115808682528918) box29713_13_gram1 box29713_13_gram36
private theorem box29713_13_gram0_checked : box29713_13_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_start = true :=
  Tree.checkToFrom_split_eq box29713_13_gram0_run box29713_13_gram0_left_eq box29713_13_gram0_right_eq box29713_13_gram1_checked box29713_13_gram36_checked

def box29713_13 : CoherenceTree 12 := .box box29713_13_gram0

theorem box29713_13_checked : box29713_13.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box29713_13_gram0)
    box29713_13_start_eq box29713_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
