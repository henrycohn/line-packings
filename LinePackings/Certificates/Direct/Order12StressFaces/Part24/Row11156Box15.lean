module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.box11156_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.box11156_15_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.box11156_15_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.box11156_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.box11156_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.box11156_15_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.box11156_15_gram96

/-! # Gram checks for row 11156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11156_15_gram3 : Tree 12 := .split 0 0x0 3 4 (67955154502452) box11156_15_gram4 box11156_15_gram23
private theorem box11156_15_gram3_checked : box11156_15_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram3_run box11156_15_gram3_left_eq box11156_15_gram3_right_eq box11156_15_gram4_checked box11156_15_gram23_checked

def box11156_15_gram37 : Tree 12 := .split 0 0x0 3 6 (91350367684883) box11156_15_gram38 box11156_15_gram61
private theorem box11156_15_gram37_checked : box11156_15_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram37_run box11156_15_gram37_left_eq box11156_15_gram37_right_eq box11156_15_gram38_checked box11156_15_gram61_checked

def box11156_15_gram36 : Tree 12 := .split 0 0x0 3 4 (67955154502452) box11156_15_gram37 box11156_15_gram88
private theorem box11156_15_gram36_checked : box11156_15_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram36_run box11156_15_gram36_left_eq box11156_15_gram36_right_eq box11156_15_gram37_checked box11156_15_gram88_checked

def box11156_15_gram2 : Tree 12 := .split 1 0x3210 3 6 (70859035774456) box11156_15_gram3 box11156_15_gram36
private theorem box11156_15_gram2_checked : box11156_15_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram2_run box11156_15_gram2_left_eq box11156_15_gram2_right_eq box11156_15_gram3_checked box11156_15_gram36_checked

def box11156_15_gram1 : Tree 12 := .split 0 0x0 3 4 (106033937051302) box11156_15_gram2 box11156_15_gram95
private theorem box11156_15_gram1_checked : box11156_15_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram1_run box11156_15_gram1_left_eq box11156_15_gram1_right_eq box11156_15_gram2_checked box11156_15_gram95_checked

def box11156_15_gram0 : Tree 12 := .split 4 0xa1425142a0427261 3 6 (111841699595311) box11156_15_gram1 box11156_15_gram96
private theorem box11156_15_gram0_checked : box11156_15_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_start = true :=
  Tree.checkToFrom_split_eq box11156_15_gram0_run box11156_15_gram0_left_eq box11156_15_gram0_right_eq box11156_15_gram1_checked box11156_15_gram96_checked

def box11156_15 : CoherenceTree 12 := .box box11156_15_gram0

theorem box11156_15_checked : box11156_15.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11156_15_gram0)
    box11156_15_start_eq box11156_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
