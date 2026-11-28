module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.box21995_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.box21995_2_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.box21995_2_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.box21995_2_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.box21995_2_gram48

/-! # Gram checks for row 21995 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_2_gram11 : Tree 12 := .split 0 0x0 1 11 (86682027774670) box21995_2_gram12 box21995_2_gram27
private theorem box21995_2_gram11_checked : box21995_2_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram11_run box21995_2_gram11_left_eq box21995_2_gram11_right_eq box21995_2_gram12_checked box21995_2_gram27_checked

def box21995_2_gram9 : Tree 12 := .split 0 0x0 0 5 (161737369898638) box21995_2_gram10 box21995_2_gram11
private theorem box21995_2_gram9_checked : box21995_2_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram9_run box21995_2_gram9_left_eq box21995_2_gram9_right_eq box21995_2_gram10_checked box21995_2_gram11_checked

def box21995_2_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (63039195157742) box21995_2_gram2 box21995_2_gram9
private theorem box21995_2_gram1_checked : box21995_2_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram1_run box21995_2_gram1_left_eq box21995_2_gram1_right_eq box21995_2_gram2_checked box21995_2_gram9_checked

def box21995_2_gram0 : Tree 12 := .split 8 0x71838051502121303210738521539460 1 11 (110324860391599) box21995_2_gram1 box21995_2_gram48
private theorem box21995_2_gram0_checked : box21995_2_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_start = true :=
  Tree.checkToFrom_split_eq box21995_2_gram0_run box21995_2_gram0_left_eq box21995_2_gram0_right_eq box21995_2_gram1_checked box21995_2_gram48_checked

def box21995_2 : CoherenceTree 12 := .box box21995_2_gram0

theorem box21995_2_checked : box21995_2.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box21995_2_gram0)
    box21995_2_start_eq box21995_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
