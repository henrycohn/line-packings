module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.box26376_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.box26376_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.box26376_14_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.box26376_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.box26376_14_gram54

/-! # Gram checks for row 26376 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26376_14_gram30 : Tree 12 := .split 0 0x0 1 11 (112713152112521) box26376_14_gram31 box26376_14_gram54
private theorem box26376_14_gram30_checked : box26376_14_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram30_run box26376_14_gram30_left_eq box26376_14_gram30_right_eq box26376_14_gram31_checked box26376_14_gram54_checked

def box26376_14_gram20 : Tree 12 := .split 4 0xb165ba81b261b041 3 11 (-66546350142046) box26376_14_gram21 box26376_14_gram30
private theorem box26376_14_gram20_checked : box26376_14_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram20_run box26376_14_gram20_left_eq box26376_14_gram20_right_eq box26376_14_gram21_checked box26376_14_gram30_checked

def box26376_14_gram4 : Tree 12 := .split 0 0x0 1 11 (88108504872408) box26376_14_gram5 box26376_14_gram20
private theorem box26376_14_gram4_checked : box26376_14_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram4_run box26376_14_gram4_left_eq box26376_14_gram4_right_eq box26376_14_gram5_checked box26376_14_gram20_checked

def box26376_14_gram0 : Tree 12 := .split 3 0x2160b3959043 3 11 (-104314338025382) box26376_14_gram1 box26376_14_gram4
private theorem box26376_14_gram0_checked : box26376_14_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_start = true :=
  Tree.checkToFrom_split_eq box26376_14_gram0_run box26376_14_gram0_left_eq box26376_14_gram0_right_eq box26376_14_gram1_checked box26376_14_gram4_checked

def box26376_14 : CoherenceTree 12 := .box box26376_14_gram0

theorem box26376_14_checked : box26376_14.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26376_14_gram0)
    box26376_14_start_eq box26376_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
