module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.box30373_15_gram128

/-! # Gram checks for row 30373 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_15_gram3 : Tree 12 := .split 6 0x509395839870807390537053 0 9 (104281052264265) box30373_15_gram4 box30373_15_gram5
private theorem box30373_15_gram3_checked : box30373_15_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram3_run box30373_15_gram3_left_eq box30373_15_gram3_right_eq box30373_15_gram4_checked box30373_15_gram5_checked

def box30373_15_gram1 : Tree 12 := .split 1 0x7093 0 5 (73665967330684) box30373_15_gram2 box30373_15_gram3
private theorem box30373_15_gram1_checked : box30373_15_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram1_run box30373_15_gram1_left_eq box30373_15_gram1_right_eq box30373_15_gram2_checked box30373_15_gram3_checked

def box30373_15_gram21 : Tree 12 := .split 0 0x0 0 9 (170154659813238) box30373_15_gram22 box30373_15_gram43
private theorem box30373_15_gram21_checked : box30373_15_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram21_run box30373_15_gram21_left_eq box30373_15_gram21_right_eq box30373_15_gram22_checked box30373_15_gram43_checked

def box30373_15_gram55 : Tree 12 := .split 8 0x50932150953050939530509395839870 0 9 (150382560895137) box30373_15_gram56 box30373_15_gram61
private theorem box30373_15_gram55_checked : box30373_15_gram55.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram55_run box30373_15_gram55_left_eq box30373_15_gram55_right_eq box30373_15_gram56_checked box30373_15_gram61_checked

def box30373_15_gram103 : Tree 12 := .split 7 0x9583987071208053705340512150 0 9 (199812808190388) box30373_15_gram104 box30373_15_gram115
private theorem box30373_15_gram103_checked : box30373_15_gram103.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram103_run box30373_15_gram103_left_eq box30373_15_gram103_right_eq box30373_15_gram104_checked box30373_15_gram115_checked

def box30373_15_gram85 : Tree 12 := .split 1 0x9130 0 5 (117627336938131) box30373_15_gram86 box30373_15_gram103
private theorem box30373_15_gram85_checked : box30373_15_gram85.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram71_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram85_run box30373_15_gram85_left_eq box30373_15_gram85_right_eq box30373_15_gram86_checked box30373_15_gram103_checked

def box30373_15_gram71 : Tree 12 := .split 1 0x2150 0 9 (189926758731338) box30373_15_gram72 box30373_15_gram85
private theorem box30373_15_gram71_checked : box30373_15_gram71.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram71_run box30373_15_gram71_left_eq box30373_15_gram71_right_eq box30373_15_gram72_checked box30373_15_gram85_checked

def box30373_15_gram70 : Tree 12 := .split 0 0x0 0 5 (132812140036813) box30373_15_gram71 box30373_15_gram128
private theorem box30373_15_gram70_checked : box30373_15_gram70.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram70_run box30373_15_gram70_left_eq box30373_15_gram70_right_eq box30373_15_gram71_checked box30373_15_gram128_checked

def box30373_15_gram54 : Tree 12 := .split 1 0x7053 0 9 (170154659813238) box30373_15_gram55 box30373_15_gram70
private theorem box30373_15_gram54_checked : box30373_15_gram54.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram54_run box30373_15_gram54_left_eq box30373_15_gram54_right_eq box30373_15_gram55_checked box30373_15_gram70_checked

def box30373_15_gram20 : Tree 12 := .split 0 0x0 0 5 (102442533839450) box30373_15_gram21 box30373_15_gram54
private theorem box30373_15_gram20_checked : box30373_15_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram20_run box30373_15_gram20_left_eq box30373_15_gram20_right_eq box30373_15_gram21_checked box30373_15_gram54_checked

def box30373_15_gram0 : Tree 12 := .split 2 0x9573a072 0 9 (130610461977037) box30373_15_gram1 box30373_15_gram20
private theorem box30373_15_gram0_checked : box30373_15_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_start = true :=
  Tree.checkToFrom_split_eq box30373_15_gram0_run box30373_15_gram0_left_eq box30373_15_gram0_right_eq box30373_15_gram1_checked box30373_15_gram20_checked

def box30373_15 : CoherenceTree 12 := .box box30373_15_gram0

theorem box30373_15_checked : box30373_15.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30373_15_gram0)
    box30373_15_start_eq box30373_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
