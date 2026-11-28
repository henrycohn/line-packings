module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.box30493_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.box30493_2_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.box30493_2_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.box30493_2_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.box30493_2_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.box30493_2_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.box30493_2_gram104

/-! # Gram checks for row 30493 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_2_gram42 : Tree 12 := .split 1 0x2153 2 3 (86682027774670) box30493_2_gram43 box30493_2_gram64
private theorem box30493_2_gram42_checked : box30493_2_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram42_run box30493_2_gram42_left_eq box30493_2_gram42_right_eq box30493_2_gram43_checked box30493_2_gram64_checked

def box30493_2_gram85 : Tree 12 := .split 3 0x63b5b3755073 2 3 (86682027774670) box30493_2_gram86 box30493_2_gram93
private theorem box30493_2_gram85_checked : box30493_2_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram41_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram85_run box30493_2_gram85_left_eq box30493_2_gram85_right_eq box30493_2_gram86_checked box30493_2_gram93_checked

def box30493_2_gram41 : Tree 12 := .split 1 0x7032 3 5 (-63039195157743) box30493_2_gram42 box30493_2_gram85
private theorem box30493_2_gram41_checked : box30493_2_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram41_run box30493_2_gram41_left_eq box30493_2_gram41_right_eq box30493_2_gram42_checked box30493_2_gram85_checked

def box30493_2_gram33 : Tree 12 := .split 0 0x0 2 3 (63039195157742) box30493_2_gram34 box30493_2_gram41
private theorem box30493_2_gram33_checked : box30493_2_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram33_run box30493_2_gram33_left_eq box30493_2_gram33_right_eq box30493_2_gram34_checked box30493_2_gram41_checked

def box30493_2_gram1 : Tree 12 := .split 0 0x0 3 5 (-110324860391599) box30493_2_gram2 box30493_2_gram33
private theorem box30493_2_gram1_checked : box30493_2_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram1_run box30493_2_gram1_left_eq box30493_2_gram1_right_eq box30493_2_gram2_checked box30493_2_gram33_checked

def box30493_2_gram0 : Tree 12 := .split 2 0xb1655061 2 3 (110324860391599) box30493_2_gram1 box30493_2_gram104
private theorem box30493_2_gram0_checked : box30493_2_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_start = true :=
  Tree.checkToFrom_split_eq box30493_2_gram0_run box30493_2_gram0_left_eq box30493_2_gram0_right_eq box30493_2_gram1_checked box30493_2_gram104_checked

def box30493_2 : CoherenceTree 12 := .box box30493_2_gram0

theorem box30493_2_checked : box30493_2.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30493_2_gram0)
    box30493_2_start_eq box30493_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
