module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.box27029_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.box27029_13_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.box27029_13_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.box27029_13_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.box27029_13_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.box27029_13_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.box27029_13_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.box27029_13_gram96

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_13_gram19 : Tree 12 := .split 0 0x0 3 11 (-62068892848982) box27029_13_gram20 box27029_13_gram45
private theorem box27029_13_gram19_checked : box27029_13_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram19_run box27029_13_gram19_left_eq box27029_13_gram19_right_eq box27029_13_gram20_checked box27029_13_gram45_checked

def box27029_13_gram11 : Tree 12 := .split 0 0x0 1 11 (85501580066697) box27029_13_gram12 box27029_13_gram19
private theorem box27029_13_gram11_checked : box27029_13_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram11_run box27029_13_gram11_left_eq box27029_13_gram11_right_eq box27029_13_gram12_checked box27029_13_gram19_checked

def box27029_13_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-96455493595635) box27029_13_gram2 box27029_13_gram11
private theorem box27029_13_gram1_checked : box27029_13_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram1_run box27029_13_gram1_left_eq box27029_13_gram1_right_eq box27029_13_gram2_checked box27029_13_gram11_checked

def box27029_13_gram67 : Tree 12 := .split 3 0xa17571b5b051 3 11 (-51069237502671) box27029_13_gram68 box27029_13_gram77
private theorem box27029_13_gram67_checked : box27029_13_gram67.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram67_run box27029_13_gram67_left_eq box27029_13_gram67_right_eq box27029_13_gram68_checked box27029_13_gram77_checked

def box27029_13_gram66 : Tree 12 := .split 0 0x0 1 11 (167807183912614) box27029_13_gram67 box27029_13_gram96
private theorem box27029_13_gram66_checked : box27029_13_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram66_run box27029_13_gram66_left_eq box27029_13_gram66_right_eq box27029_13_gram67_checked box27029_13_gram96_checked

def box27029_13_gram64 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-74456182903014) box27029_13_gram65 box27029_13_gram66
private theorem box27029_13_gram64_checked : box27029_13_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram64_run box27029_13_gram64_left_eq box27029_13_gram64_right_eq box27029_13_gram65_checked box27029_13_gram66_checked

def box27029_13_gram0 : Tree 12 := .split 10 0x54104210321050212150a3b5b352b152b0528271 1 11 (126654381989656) box27029_13_gram1 box27029_13_gram64
private theorem box27029_13_gram0_checked : box27029_13_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_start = true :=
  Tree.checkToFrom_split_eq box27029_13_gram0_run box27029_13_gram0_left_eq box27029_13_gram0_right_eq box27029_13_gram1_checked box27029_13_gram64_checked

def box27029_13 : CoherenceTree 12 := .box box27029_13_gram0

theorem box27029_13_checked : box27029_13.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27029_13_gram0)
    box27029_13_start_eq box27029_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
