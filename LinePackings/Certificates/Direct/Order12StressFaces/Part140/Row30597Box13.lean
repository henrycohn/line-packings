module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.box30597_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.box30597_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.box30597_13_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.box30597_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.box30597_13_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.box30597_13_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.box30597_13_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.box30597_13_gram84

/-! # Gram checks for row 30597 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_13_gram3 : Tree 12 := .split 1 0x3210 1 10 (111609922075424) box30597_13_gram4 box30597_13_gram15
private theorem box30597_13_gram3_checked : box30597_13_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram3_run box30597_13_gram3_left_eq box30597_13_gram3_right_eq box30597_13_gram4_checked box30597_13_gram15_checked

def box30597_13_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (115588384889972) box30597_13_gram2 box30597_13_gram3
private theorem box30597_13_gram1_checked : box30597_13_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram1_run box30597_13_gram1_left_eq box30597_13_gram1_right_eq box30597_13_gram2_checked box30597_13_gram3_checked

def box30597_13_gram67 : Tree 12 := .split 3 0x645254717152 1 10 (192734975208881) box30597_13_gram68 box30597_13_gram75
private theorem box30597_13_gram67_checked : box30597_13_gram67.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram67_run box30597_13_gram67_left_eq box30597_13_gram67_right_eq box30597_13_gram68_checked box30597_13_gram75_checked

def box30597_13_gram66 : Tree 12 := .split 0 0x0 1 2 (140484771221932) box30597_13_gram67 box30597_13_gram84
private theorem box30597_13_gram66_checked : box30597_13_gram66.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram66_run box30597_13_gram66_left_eq box30597_13_gram66_right_eq box30597_13_gram67_checked box30597_13_gram84_checked

def box30597_13_gram44 : Tree 12 := .split 1 0x3210 1 10 (176509964582190) box30597_13_gram45 box30597_13_gram66
private theorem box30597_13_gram44_checked : box30597_13_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram44_run box30597_13_gram44_left_eq box30597_13_gram44_right_eq box30597_13_gram45_checked box30597_13_gram66_checked

def box30597_13_gram36 : Tree 12 := .split 2 0x81a5a451 1 2 (112376880799928) box30597_13_gram37 box30597_13_gram44
private theorem box30597_13_gram36_checked : box30597_13_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram36_run box30597_13_gram36_left_eq box30597_13_gram36_right_eq box30597_13_gram37_checked box30597_13_gram44_checked

def box30597_13_gram0 : Tree 12 := .split 6 0xa675a1752175a7b2b7a2b062 1 10 (144059943328807) box30597_13_gram1 box30597_13_gram36
private theorem box30597_13_gram0_checked : box30597_13_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_start = true :=
  Tree.checkToFrom_split_eq box30597_13_gram0_run box30597_13_gram0_left_eq box30597_13_gram0_right_eq box30597_13_gram1_checked box30597_13_gram36_checked

def box30597_13 : CoherenceTree 12 := .box box30597_13_gram0

theorem box30597_13_checked : box30597_13.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30597_13_gram0)
    box30597_13_start_eq box30597_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
