module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.box27924_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.box27924_15_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.box27924_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.box27924_15_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.box27924_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.box27924_15_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.box27924_15_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.box27924_15_gram84

/-! # Gram checks for row 27924 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_15_gram17 : Tree 12 := .split 0 0x0 1 7 (-91908701517953) box27924_15_gram18 box27924_15_gram35
private theorem box27924_15_gram17_checked : box27924_15_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram17_run box27924_15_gram17_left_eq box27924_15_gram17_right_eq box27924_15_gram18_checked box27924_15_gram35_checked

def box27924_15_gram60 : Tree 12 := .split 1 0x5471 3 7 (84557998392740) box27924_15_gram61 box27924_15_gram74
private theorem box27924_15_gram60_checked : box27924_15_gram60.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram60_run box27924_15_gram60_left_eq box27924_15_gram60_right_eq box27924_15_gram61_checked box27924_15_gram74_checked

def box27924_15_gram52 : Tree 12 := .split 3 0x928797833271 1 7 (-91908701517953) box27924_15_gram53 box27924_15_gram60
private theorem box27924_15_gram52_checked : box27924_15_gram52.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram52_run box27924_15_gram52_left_eq box27924_15_gram52_right_eq box27924_15_gram53_checked box27924_15_gram60_checked

def box27924_15_gram16 : Tree 12 := .split 1 0x8271 3 7 (66330789579694) box27924_15_gram17 box27924_15_gram52
private theorem box27924_15_gram16_checked : box27924_15_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram16_run box27924_15_gram16_left_eq box27924_15_gram16_right_eq box27924_15_gram17_checked box27924_15_gram52_checked

def box27924_15_gram15 : Tree 12 := .split 0 0x0 1 7 (-71231258329836) box27924_15_gram16 box27924_15_gram83
private theorem box27924_15_gram15_checked : box27924_15_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram15_run box27924_15_gram15_left_eq box27924_15_gram15_right_eq box27924_15_gram16_checked box27924_15_gram83_checked

def box27924_15_gram14 : Tree 12 := .split 0 0x0 3 7 (102785207205787) box27924_15_gram15 box27924_15_gram84
private theorem box27924_15_gram14_checked : box27924_15_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram14_run box27924_15_gram14_left_eq box27924_15_gram14_right_eq box27924_15_gram15_checked box27924_15_gram84_checked

def box27924_15_gram0 : Tree 12 := .split 3 0x7398a184b093 1 7 (-112586144706069) box27924_15_gram1 box27924_15_gram14
private theorem box27924_15_gram0_checked : box27924_15_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_start = true :=
  Tree.checkToFrom_split_eq box27924_15_gram0_run box27924_15_gram0_left_eq box27924_15_gram0_right_eq box27924_15_gram1_checked box27924_15_gram14_checked

def box27924_15 : CoherenceTree 12 := .box box27924_15_gram0

theorem box27924_15_checked : box27924_15.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27924_15_gram0)
    box27924_15_start_eq box27924_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
