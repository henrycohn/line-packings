module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.box26376_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.box26376_12_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.box26376_12_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.box26376_12_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.box26376_12_gram42

/-! # Gram checks for row 26376 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26376_12_gram24 : Tree 12 := .split 0 0x0 1 11 (112500011009752) box26376_12_gram25 box26376_12_gram42
private theorem box26376_12_gram24_checked : box26376_12_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram24_run box26376_12_gram24_left_eq box26376_12_gram24_right_eq box26376_12_gram25_checked box26376_12_gram42_checked

def box26376_12_gram16 : Tree 12 := .split 4 0xb165ba81b261b041 3 11 (-65379215690816) box26376_12_gram17 box26376_12_gram24
private theorem box26376_12_gram16_checked : box26376_12_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram16_run box26376_12_gram16_left_eq box26376_12_gram16_right_eq box26376_12_gram17_checked box26376_12_gram24_checked

def box26376_12_gram4 : Tree 12 := .split 0 0x0 1 11 (87103863206534) box26376_12_gram5 box26376_12_gram16
private theorem box26376_12_gram4_checked : box26376_12_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram4_run box26376_12_gram4_left_eq box26376_12_gram4_right_eq box26376_12_gram5_checked box26376_12_gram16_checked

def box26376_12_gram0 : Tree 12 := .split 2 0xb3959043 3 11 (-104170269897174) box26376_12_gram1 box26376_12_gram4
private theorem box26376_12_gram0_checked : box26376_12_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_start = true :=
  Tree.checkToFrom_split_eq box26376_12_gram0_run box26376_12_gram0_left_eq box26376_12_gram0_right_eq box26376_12_gram1_checked box26376_12_gram4_checked

def box26376_12 : CoherenceTree 12 := .box box26376_12_gram0

theorem box26376_12_checked : box26376_12.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26376_12_gram0)
    box26376_12_start_eq box26376_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
