module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.box17549_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.box17549_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.box17549_12_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.box17549_12_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.box17549_12_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.box17549_12_gram38

/-! # Gram checks for row 17549 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17549_12_gram21 : Tree 12 := .split 3 0x432150213210 1 5 (186348308375781) box17549_12_gram22 box17549_12_gram29
private theorem box17549_12_gram21_checked : box17549_12_gram21.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box17549_12_gram21_run box17549_12_gram21_left_eq box17549_12_gram21_right_eq box17549_12_gram22_checked box17549_12_gram29_checked

def box17549_12_gram17 : Tree 12 := .split 0 0x0 1 2 (60472846430815) box17549_12_gram18 box17549_12_gram21
private theorem box17549_12_gram17_checked : box17549_12_gram17.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_12_gram17_run box17549_12_gram17_left_eq box17549_12_gram17_right_eq box17549_12_gram18_checked box17549_12_gram21_checked

def box17549_12_gram5 : Tree 12 := .split 3 0x426564b23241 1 5 (164106066822922) box17549_12_gram6 box17549_12_gram17
private theorem box17549_12_gram5_checked : box17549_12_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_12_gram5_run box17549_12_gram5_left_eq box17549_12_gram5_right_eq box17549_12_gram6_checked box17549_12_gram17_checked

def box17549_12_gram4 : Tree 12 := .split 2 0x426564b2 1 2 (90789704607014) box17549_12_gram5 box17549_12_gram38
private theorem box17549_12_gram4_checked : box17549_12_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_12_gram4_run box17549_12_gram4_left_eq box17549_12_gram4_right_eq box17549_12_gram5_checked box17549_12_gram38_checked

def box17549_12_gram0 : Tree 12 := .split 0 0x0 1 5 (119621583717204) box17549_12_gram1 box17549_12_gram4
private theorem box17549_12_gram0_checked : box17549_12_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_start = true :=
  Tree.checkToFrom_split_eq box17549_12_gram0_run box17549_12_gram0_left_eq box17549_12_gram0_right_eq box17549_12_gram1_checked box17549_12_gram4_checked

def box17549_12 : CoherenceTree 12 := .box box17549_12_gram0

theorem box17549_12_checked : box17549_12.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17549_12_gram0)
    box17549_12_start_eq box17549_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
