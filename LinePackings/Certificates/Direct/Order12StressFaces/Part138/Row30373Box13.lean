module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.box30373_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.box30373_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.box30373_13_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.box30373_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.box30373_13_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.box30373_13_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.box30373_13_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.box30373_13_gram98

/-! # Gram checks for row 30373 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_13_gram79 : Tree 12 := .split 7 0x9583987082707120705340512150 0 9 (198882571935341) box30373_13_gram80 box30373_13_gram89
private theorem box30373_13_gram79_checked : box30373_13_gram79.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram79_run box30373_13_gram79_left_eq box30373_13_gram79_right_eq box30373_13_gram80_checked box30373_13_gram89_checked

def box30373_13_gram71 : Tree 12 := .split 1 0x9130 0 5 (118873154208745) box30373_13_gram72 box30373_13_gram79
private theorem box30373_13_gram71_checked : box30373_13_gram71.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram71_run box30373_13_gram71_left_eq box30373_13_gram71_right_eq box30373_13_gram72_checked box30373_13_gram79_checked

def box30373_13_gram57 : Tree 12 := .split 1 0x2150 0 9 (188805158035109) box30373_13_gram58 box30373_13_gram71
private theorem box30373_13_gram57_checked : box30373_13_gram57.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram57_run box30373_13_gram57_left_eq box30373_13_gram57_right_eq box30373_13_gram58_checked box30373_13_gram71_checked

def box30373_13_gram56 : Tree 12 := .split 1 0x9130 0 5 (134900270631387) box30373_13_gram57 box30373_13_gram98
private theorem box30373_13_gram56_checked : box30373_13_gram56.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram56_run box30373_13_gram56_left_eq box30373_13_gram56_right_eq box30373_13_gram57_checked box30373_13_gram98_checked

def box30373_13_gram42 : Tree 12 := .split 1 0x7053 0 9 (168650330234646) box30373_13_gram43 box30373_13_gram56
private theorem box30373_13_gram42_checked : box30373_13_gram42.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram42_run box30373_13_gram42_left_eq box30373_13_gram42_right_eq box30373_13_gram43_checked box30373_13_gram56_checked

def box30373_13_gram18 : Tree 12 := .split 0 0x0 0 5 (102846037786103) box30373_13_gram19 box30373_13_gram42
private theorem box30373_13_gram18_checked : box30373_13_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram18_run box30373_13_gram18_left_eq box30373_13_gram18_right_eq box30373_13_gram19_checked box30373_13_gram42_checked

def box30373_13_gram0 : Tree 12 := .split 3 0x95739273a072 0 9 (128340674633720) box30373_13_gram1 box30373_13_gram18
private theorem box30373_13_gram0_checked : box30373_13_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_start = true :=
  Tree.checkToFrom_split_eq box30373_13_gram0_run box30373_13_gram0_left_eq box30373_13_gram0_right_eq box30373_13_gram1_checked box30373_13_gram18_checked

def box30373_13 : CoherenceTree 12 := .box box30373_13_gram0

theorem box30373_13_checked : box30373_13.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30373_13_gram0)
    box30373_13_start_eq box30373_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
