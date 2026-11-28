module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.box30300_11_gram128

/-! # Gram checks for row 30300 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_11_gram5 : Tree 12 := .split 1 0x5362 4 5 (91722114388692) box30300_11_gram6 box30300_11_gram17
private theorem box30300_11_gram5_checked : box30300_11_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram5_run box30300_11_gram5_left_eq box30300_11_gram5_right_eq box30300_11_gram6_checked box30300_11_gram17_checked

def box30300_11_gram70 : Tree 12 := .split 2 0xb465a654 4 5 (102759805052624) box30300_11_gram71 box30300_11_gram82
private theorem box30300_11_gram70_checked : box30300_11_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram70_run box30300_11_gram70_left_eq box30300_11_gram70_right_eq box30300_11_gram71_checked box30300_11_gram82_checked

def box30300_11_gram54 : Tree 12 := .split 1 0xa254 5 6 (86329924782289) box30300_11_gram55 box30300_11_gram70
private theorem box30300_11_gram54_checked : box30300_11_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram54_run box30300_11_gram54_left_eq box30300_11_gram54_right_eq box30300_11_gram55_checked box30300_11_gram70_checked

def box30300_11_gram28 : Tree 12 := .split 0 0x0 4 5 (91722114388692) box30300_11_gram29 box30300_11_gram54
private theorem box30300_11_gram28_checked : box30300_11_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram28_run box30300_11_gram28_left_eq box30300_11_gram28_right_eq box30300_11_gram29_checked box30300_11_gram54_checked

def box30300_11_gram4 : Tree 12 := .split 3 0xb194b4659154 5 6 (66051939989892) box30300_11_gram5 box30300_11_gram28
private theorem box30300_11_gram4_checked : box30300_11_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram4_run box30300_11_gram4_left_eq box30300_11_gram4_right_eq box30300_11_gram5_checked box30300_11_gram28_checked

def box30300_11_gram2 : Tree 12 := .split 0 0x0 4 5 (69646733060827) box30300_11_gram3 box30300_11_gram4
private theorem box30300_11_gram2_checked : box30300_11_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram2_run box30300_11_gram2_left_eq box30300_11_gram2_right_eq box30300_11_gram3_checked box30300_11_gram4_checked

def box30300_11_gram1 : Tree 12 := .split 0 0x0 5 6 (106607909574686) box30300_11_gram2 box30300_11_gram85
private theorem box30300_11_gram1_checked : box30300_11_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram1_run box30300_11_gram1_left_eq box30300_11_gram1_right_eq box30300_11_gram2_checked box30300_11_gram85_checked

def box30300_11_gram106 : Tree 12 := .split 10 0x6032326553613165b59453105486316553625062 4 5 (136472877954034) box30300_11_gram107 box30300_11_gram114
private theorem box30300_11_gram106_checked : box30300_11_gram106.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram105_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram106_run box30300_11_gram106_left_eq box30300_11_gram106_right_eq box30300_11_gram107_checked box30300_11_gram114_checked

def box30300_11_gram105 : Tree 12 := .split 0 0x0 5 6 (52533431419642) box30300_11_gram106 box30300_11_gram117
private theorem box30300_11_gram105_checked : box30300_11_gram105.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram105_run box30300_11_gram105_left_eq box30300_11_gram105_right_eq box30300_11_gram106_checked box30300_11_gram117_checked

def box30300_11_gram104 : Tree 12 := .split 8 0x314040515486b465a254504265415041 5 6 (79570892434186) box30300_11_gram105 box30300_11_gram128
private theorem box30300_11_gram104_checked : box30300_11_gram104.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram104_run box30300_11_gram104_left_eq box30300_11_gram104_right_eq box30300_11_gram105_checked box30300_11_gram128_checked

def box30300_11_gram0 : Tree 12 := .split 6 0x532060323260603296b87263 4 5 (113797495716557) box30300_11_gram1 box30300_11_gram104
private theorem box30300_11_gram0_checked : box30300_11_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_start = true :=
  Tree.checkToFrom_split_eq box30300_11_gram0_run box30300_11_gram0_left_eq box30300_11_gram0_right_eq box30300_11_gram1_checked box30300_11_gram104_checked

def box30300_11 : CoherenceTree 12 := .box box30300_11_gram0

theorem box30300_11_checked : box30300_11.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30300_11_gram0)
    box30300_11_start_eq box30300_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
