module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.box26376_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.box26376_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.box26376_15_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.box26376_15_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.box26376_15_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.box26376_15_gram56

/-! # Gram checks for row 26376 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26376_15_gram33 : Tree 12 := .split 0 0x0 3 11 (-48501970733592) box26376_15_gram34 box26376_15_gram45
private theorem box26376_15_gram33_checked : box26376_15_gram33.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram33_run box26376_15_gram33_left_eq box26376_15_gram33_right_eq box26376_15_gram34_checked box26376_15_gram45_checked

def box26376_15_gram32 : Tree 12 := .split 0 0x0 1 11 (112804524767059) box26376_15_gram33 box26376_15_gram56
private theorem box26376_15_gram32_checked : box26376_15_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram32_run box26376_15_gram32_left_eq box26376_15_gram32_right_eq box26376_15_gram33_checked box26376_15_gram56_checked

def box26376_15_gram22 : Tree 12 := .split 5 0x91b5b165ba81b261b041 3 11 (-67127569513581) box26376_15_gram23 box26376_15_gram32
private theorem box26376_15_gram22_checked : box26376_15_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram22_run box26376_15_gram22_left_eq box26376_15_gram22_right_eq box26376_15_gram23_checked box26376_15_gram32_checked

def box26376_15_gram4 : Tree 12 := .split 0 0x0 1 11 (88603992373895) box26376_15_gram5 box26376_15_gram22
private theorem box26376_15_gram4_checked : box26376_15_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram4_run box26376_15_gram4_left_eq box26376_15_gram4_right_eq box26376_15_gram5_checked box26376_15_gram22_checked

def box26376_15_gram0 : Tree 12 := .split 4 0x2160b3959043b061 3 11 (-104378767073559) box26376_15_gram1 box26376_15_gram4
private theorem box26376_15_gram0_checked : box26376_15_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_start = true :=
  Tree.checkToFrom_split_eq box26376_15_gram0_run box26376_15_gram0_left_eq box26376_15_gram0_right_eq box26376_15_gram1_checked box26376_15_gram4_checked

def box26376_15 : CoherenceTree 12 := .box box26376_15_gram0

theorem box26376_15_checked : box26376_15.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26376_15_gram0)
    box26376_15_start_eq box26376_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
