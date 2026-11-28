module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.box30336_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.box30336_13_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.box30336_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.box30336_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.box30336_13_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.box30336_13_gram42

/-! # Gram checks for row 30336 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30336_13_gram10 : Tree 12 := .split 2 0xa6946487 4 7 (-93328210768595) box30336_13_gram11 box30336_13_gram18
private theorem box30336_13_gram10_checked : box30336_13_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram10_run box30336_13_gram10_left_eq box30336_13_gram10_right_eq box30336_13_gram11_checked box30336_13_gram18_checked

def box30336_13_gram8 : Tree 12 := .split 5 0xa19771a4a19771b471a4 7 8 (71446237879838) box30336_13_gram9 box30336_13_gram10
private theorem box30336_13_gram8_checked : box30336_13_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram8_run box30336_13_gram8_left_eq box30336_13_gram8_right_eq box30336_13_gram9_checked box30336_13_gram10_checked

def box30336_13_gram7 : Tree 12 := .split 0 0x0 4 7 (-71446237879839) box30336_13_gram8 box30336_13_gram41
private theorem box30336_13_gram7_checked : box30336_13_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram7_run box30336_13_gram7_left_eq box30336_13_gram7_right_eq box30336_13_gram8_checked box30336_13_gram41_checked

def box30336_13_gram6 : Tree 12 := .split 1 0xa974 7 8 (115210183657349) box30336_13_gram7 box30336_13_gram42
private theorem box30336_13_gram6_checked : box30336_13_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram6_run box30336_13_gram6_left_eq box30336_13_gram6_right_eq box30336_13_gram7_checked box30336_13_gram42_checked

def box30336_13_gram0 : Tree 12 := .split 3 0x91b482a37263 4 7 (-115210183657350) box30336_13_gram1 box30336_13_gram6
private theorem box30336_13_gram0_checked : box30336_13_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_start = true :=
  Tree.checkToFrom_split_eq box30336_13_gram0_run box30336_13_gram0_left_eq box30336_13_gram0_right_eq box30336_13_gram1_checked box30336_13_gram6_checked

def box30336_13 : CoherenceTree 12 := .box box30336_13_gram0

theorem box30336_13_checked : box30336_13.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30336_13_gram0)
    box30336_13_start_eq box30336_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
