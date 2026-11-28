module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.box26376_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.box26376_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.box26376_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.box26376_13_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.box26376_13_gram48

/-! # Gram checks for row 26376 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26376_13_gram28 : Tree 12 := .split 0 0x0 1 11 (112611526412012) box26376_13_gram29 box26376_13_gram48
private theorem box26376_13_gram28_checked : box26376_13_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram28_run box26376_13_gram28_left_eq box26376_13_gram28_right_eq box26376_13_gram29_checked box26376_13_gram48_checked

def box26376_13_gram18 : Tree 12 := .split 4 0xb16565b1ba81b041 3 11 (-65963563216034) box26376_13_gram19 box26376_13_gram28
private theorem box26376_13_gram18_checked : box26376_13_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram18_run box26376_13_gram18_left_eq box26376_13_gram18_right_eq box26376_13_gram19_checked box26376_13_gram28_checked

def box26376_13_gram4 : Tree 12 := .split 0 0x0 1 11 (87608403215897) box26376_13_gram5 box26376_13_gram18
private theorem box26376_13_gram4_checked : box26376_13_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram4_run box26376_13_gram4_left_eq box26376_13_gram4_right_eq box26376_13_gram5_checked box26376_13_gram18_checked

def box26376_13_gram0 : Tree 12 := .split 4 0x91b5b395b1659043 3 11 (-104244834329740) box26376_13_gram1 box26376_13_gram4
private theorem box26376_13_gram0_checked : box26376_13_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_start = true :=
  Tree.checkToFrom_split_eq box26376_13_gram0_run box26376_13_gram0_left_eq box26376_13_gram0_right_eq box26376_13_gram1_checked box26376_13_gram4_checked

def box26376_13 : CoherenceTree 12 := .box box26376_13_gram0

theorem box26376_13_checked : box26376_13.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26376_13_gram0)
    box26376_13_start_eq box26376_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
