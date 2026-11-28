module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.box27689_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.box27689_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.box27689_11_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.box27689_11_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.box27689_11_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.box27689_11_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.box27689_11_gram92

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_11_gram5 : Tree 12 := .split 0 0x0 1 7 (-92663385251509) box27689_11_gram6 box27689_11_gram11
private theorem box27689_11_gram5_checked : box27689_11_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram5_run box27689_11_gram5_left_eq box27689_11_gram5_right_eq box27689_11_gram6_checked box27689_11_gram11_checked

def box27689_11_gram4 : Tree 12 := .split 1 0x8271 3 7 (74273345197498) box27689_11_gram5 box27689_11_gram32
private theorem box27689_11_gram4_checked : box27689_11_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram4_run box27689_11_gram4_left_eq box27689_11_gram4_right_eq box27689_11_gram5_checked box27689_11_gram32_checked

def box27689_11_gram39 : Tree 12 := .split 1 0x9174 3 7 (74273345197498) box27689_11_gram40 box27689_11_gram67
private theorem box27689_11_gram39_checked : box27689_11_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram39_run box27689_11_gram39_left_eq box27689_11_gram39_right_eq box27689_11_gram40_checked box27689_11_gram67_checked

def box27689_11_gram3 : Tree 12 := .split 0 0x0 1 7 (-70274246969372) box27689_11_gram4 box27689_11_gram39
private theorem box27689_11_gram3_checked : box27689_11_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram3_run box27689_11_gram3_left_eq box27689_11_gram3_right_eq box27689_11_gram4_checked box27689_11_gram39_checked

def box27689_11_gram2 : Tree 12 := .split 0 0x0 3 7 (118922601472234) box27689_11_gram3 box27689_11_gram92
private theorem box27689_11_gram2_checked : box27689_11_gram2.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram2_run box27689_11_gram2_left_eq box27689_11_gram2_right_eq box27689_11_gram3_checked box27689_11_gram92_checked

def box27689_11_gram0 : Tree 12 := .split 5 0x97b476b2b27676b264b7 1 7 (-115052523533645) box27689_11_gram1 box27689_11_gram2
private theorem box27689_11_gram0_checked : box27689_11_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_start = true :=
  Tree.checkToFrom_split_eq box27689_11_gram0_run box27689_11_gram0_left_eq box27689_11_gram0_right_eq box27689_11_gram1_checked box27689_11_gram2_checked

def box27689_11 : CoherenceTree 12 := .box box27689_11_gram0

theorem box27689_11_checked : box27689_11.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27689_11_gram0)
    box27689_11_start_eq box27689_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
