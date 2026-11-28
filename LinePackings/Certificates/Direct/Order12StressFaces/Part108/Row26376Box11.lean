module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.box26376_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.box26376_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.box26376_11_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.box26376_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.box26376_11_gram36

/-! # Gram checks for row 26376 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26376_11_gram22 : Tree 12 := .split 0 0x0 1 11 (112378962269535) box26376_11_gram23 box26376_11_gram36
private theorem box26376_11_gram22_checked : box26376_11_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram22_run box26376_11_gram22_left_eq box26376_11_gram22_right_eq box26376_11_gram23_checked box26376_11_gram36_checked

def box26376_11_gram14 : Tree 12 := .split 7 0xb16565b1b16565b1b165ba81b041 3 11 (-64793314525564) box26376_11_gram15 box26376_11_gram22
private theorem box26376_11_gram14_checked : box26376_11_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram14_run box26376_11_gram14_left_eq box26376_11_gram14_right_eq box26376_11_gram15_checked box26376_11_gram22_checked

def box26376_11_gram4 : Tree 12 := .split 0 0x0 1 11 (86595056486745) box26376_11_gram5 box26376_11_gram14
private theorem box26376_11_gram4_checked : box26376_11_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram4_run box26376_11_gram4_left_eq box26376_11_gram4_right_eq box26376_11_gram5_checked box26376_11_gram14_checked

def box26376_11_gram0 : Tree 12 := .split 2 0xb3959043 3 11 (-104090658646030) box26376_11_gram1 box26376_11_gram4
private theorem box26376_11_gram0_checked : box26376_11_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_start = true :=
  Tree.checkToFrom_split_eq box26376_11_gram0_run box26376_11_gram0_left_eq box26376_11_gram0_right_eq box26376_11_gram1_checked box26376_11_gram4_checked

def box26376_11 : CoherenceTree 12 := .box box26376_11_gram0

theorem box26376_11_checked : box26376_11.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26376_11_gram0)
    box26376_11_start_eq box26376_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
