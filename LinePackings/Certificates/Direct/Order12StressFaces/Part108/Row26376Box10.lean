module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.box26376_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.box26376_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.box26376_10_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.box26376_10_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.box26376_10_gram34

/-! # Gram checks for row 26376 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26376_10_gram20 : Tree 12 := .split 0 0x0 1 11 (112248724932610) box26376_10_gram21 box26376_10_gram34
private theorem box26376_10_gram20_checked : box26376_10_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram20_run box26376_10_gram20_left_eq box26376_10_gram20_right_eq box26376_10_gram21_checked box26376_10_gram34_checked

def box26376_10_gram12 : Tree 12 := .split 3 0xb165ba81b041 3 11 (-64205866683357) box26376_10_gram13 box26376_10_gram20
private theorem box26376_10_gram12_checked : box26376_10_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram12_run box26376_10_gram12_left_eq box26376_10_gram12_right_eq box26376_10_gram13_checked box26376_10_gram20_checked

def box26376_10_gram4 : Tree 12 := .split 0 0x0 1 11 (86082150644911) box26376_10_gram5 box26376_10_gram12
private theorem box26376_10_gram4_checked : box26376_10_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram4_run box26376_10_gram4_left_eq box26376_10_gram4_right_eq box26376_10_gram5_checked box26376_10_gram12_checked

def box26376_10_gram0 : Tree 12 := .split 2 0xb3959043 3 11 (-104006014502463) box26376_10_gram1 box26376_10_gram4
private theorem box26376_10_gram0_checked : box26376_10_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_start = true :=
  Tree.checkToFrom_split_eq box26376_10_gram0_run box26376_10_gram0_left_eq box26376_10_gram0_right_eq box26376_10_gram1_checked box26376_10_gram4_checked

def box26376_10 : CoherenceTree 12 := .box box26376_10_gram0

theorem box26376_10_checked : box26376_10.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26376_10_gram0)
    box26376_10_start_eq box26376_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
