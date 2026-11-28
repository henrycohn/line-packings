module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.box23791_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.box23791_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.box23791_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.box23791_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.box23791_13_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.box23791_13_gram64

/-! # Gram checks for row 23791 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_13_gram5 : Tree 12 := .split 0 0x0 1 2 (87798559141347) box23791_13_gram6 box23791_13_gram23
private theorem box23791_13_gram5_checked : box23791_13_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram5_run box23791_13_gram5_left_eq box23791_13_gram5_right_eq box23791_13_gram6_checked box23791_13_gram23_checked

def box23791_13_gram1 : Tree 12 := .split 1 0x2130 0 7 (84556088522363) box23791_13_gram2 box23791_13_gram5
private theorem box23791_13_gram1_checked : box23791_13_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram1_run box23791_13_gram1_left_eq box23791_13_gram1_right_eq box23791_13_gram2_checked box23791_13_gram5_checked

def box23791_13_gram54 : Tree 12 := .split 0 0x0 1 2 (87798559141347) box23791_13_gram55 box23791_13_gram64
private theorem box23791_13_gram54_checked : box23791_13_gram54.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram54_run box23791_13_gram54_left_eq box23791_13_gram54_right_eq box23791_13_gram55_checked box23791_13_gram64_checked

def box23791_13_gram36 : Tree 12 := .split 0 0x0 0 7 (167492001930554) box23791_13_gram37 box23791_13_gram54
private theorem box23791_13_gram36_checked : box23791_13_gram36.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram36_run box23791_13_gram36_left_eq box23791_13_gram36_right_eq box23791_13_gram37_checked box23791_13_gram54_checked

def box23791_13_gram0 : Tree 12 := .split 0 0x0 0 7 (126024018025536) box23791_13_gram1 box23791_13_gram36
private theorem box23791_13_gram0_checked : box23791_13_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_start = true :=
  Tree.checkToFrom_split_eq box23791_13_gram0_run box23791_13_gram0_left_eq box23791_13_gram0_right_eq box23791_13_gram1_checked box23791_13_gram36_checked

def box23791_13 : CoherenceTree 12 := .box box23791_13_gram0

theorem box23791_13_checked : box23791_13.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23791_13_gram0)
    box23791_13_start_eq box23791_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
