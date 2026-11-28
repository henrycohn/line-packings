module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.box27970_13_gram118

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_13_gram10 : Tree 12 := .split 0 0x0 1 11 (54170357454130) box27970_13_gram11 box27970_13_gram34
private theorem box27970_13_gram10_checked : box27970_13_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram10_run box27970_13_gram10_left_eq box27970_13_gram10_right_eq box27970_13_gram11_checked box27970_13_gram34_checked

def box27970_13_gram2 : Tree 12 := .split 0 0x0 3 11 (-163640562402262) box27970_13_gram3 box27970_13_gram10
private theorem box27970_13_gram2_checked : box27970_13_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram2_run box27970_13_gram2_left_eq box27970_13_gram2_right_eq box27970_13_gram3_checked box27970_13_gram10_checked

def box27970_13_gram1 : Tree 12 := .split 1 0xb183 1 11 (80658422805933) box27970_13_gram2 box27970_13_gram49
private theorem box27970_13_gram1_checked : box27970_13_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram1_run box27970_13_gram1_left_eq box27970_13_gram1_right_eq box27970_13_gram2_checked box27970_13_gram49_checked

def box27970_13_gram53 : Tree 12 := .split 0 0x0 3 11 (-95661427252296) box27970_13_gram54 box27970_13_gram69
private theorem box27970_13_gram53_checked : box27970_13_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram53_run box27970_13_gram53_left_eq box27970_13_gram53_right_eq box27970_13_gram54_checked box27970_13_gram69_checked

def box27970_13_gram84 : Tree 12 := .split 1 0xb451 3 11 (-95661427252296) box27970_13_gram85 box27970_13_gram102
private theorem box27970_13_gram84_checked : box27970_13_gram84.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram84_run box27970_13_gram84_left_eq box27970_13_gram84_right_eq box27970_13_gram85_checked box27970_13_gram102_checked

def box27970_13_gram52 : Tree 12 := .split 0 0x0 1 11 (70745119805688) box27970_13_gram53 box27970_13_gram84
private theorem box27970_13_gram52_checked : box27970_13_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram52_run box27970_13_gram52_left_eq box27970_13_gram52_right_eq box27970_13_gram53_checked box27970_13_gram84_checked

def box27970_13_gram51 : Tree 12 := .split 0 0x0 3 11 (-73001715535640) box27970_13_gram52 box27970_13_gram117
private theorem box27970_13_gram51_checked : box27970_13_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram51_run box27970_13_gram51_left_eq box27970_13_gram51_right_eq box27970_13_gram52_checked box27970_13_gram117_checked

def box27970_13_gram50 : Tree 12 := .split 0 0x0 1 11 (113807947509048) box27970_13_gram51 box27970_13_gram118
private theorem box27970_13_gram50_checked : box27970_13_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram50_run box27970_13_gram50_left_eq box27970_13_gram50_right_eq box27970_13_gram51_checked box27970_13_gram118_checked

def box27970_13_gram0 : Tree 12 := .split 10 0x3210213032102130321021303210213096a5a395 3 11 (-118321138968951) box27970_13_gram1 box27970_13_gram50
private theorem box27970_13_gram0_checked : box27970_13_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_start = true :=
  Tree.checkToFrom_split_eq box27970_13_gram0_run box27970_13_gram0_left_eq box27970_13_gram0_right_eq box27970_13_gram1_checked box27970_13_gram50_checked

def box27970_13 : CoherenceTree 12 := .box box27970_13_gram0

theorem box27970_13_checked : box27970_13.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27970_13_gram0)
    box27970_13_start_eq box27970_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
