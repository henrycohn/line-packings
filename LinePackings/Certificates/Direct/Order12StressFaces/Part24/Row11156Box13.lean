module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.box11156_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.box11156_13_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.box11156_13_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.box11156_13_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.box11156_13_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.box11156_13_gram66

/-! # Gram checks for row 11156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11156_13_gram23 : Tree 12 := .split 0 0x0 3 6 (91250198188915) box11156_13_gram24 box11156_13_gram39
private theorem box11156_13_gram23_checked : box11156_13_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram23_run box11156_13_gram23_left_eq box11156_13_gram23_right_eq box11156_13_gram24_checked box11156_13_gram39_checked

def box11156_13_gram22 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11156_13_gram23 box11156_13_gram60
private theorem box11156_13_gram22_checked : box11156_13_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram22_run box11156_13_gram22_left_eq box11156_13_gram22_right_eq box11156_13_gram23_checked box11156_13_gram60_checked

def box11156_13_gram2 : Tree 12 := .split 1 0x3210 3 6 (70060896160053) box11156_13_gram3 box11156_13_gram22
private theorem box11156_13_gram2_checked : box11156_13_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram2_run box11156_13_gram2_left_eq box11156_13_gram2_right_eq box11156_13_gram3_checked box11156_13_gram22_checked

def box11156_13_gram1 : Tree 12 := .split 0 0x0 3 4 (105097415515507) box11156_13_gram2 box11156_13_gram65
private theorem box11156_13_gram1_checked : box11156_13_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram1_run box11156_13_gram1_left_eq box11156_13_gram1_right_eq box11156_13_gram2_checked box11156_13_gram65_checked

def box11156_13_gram0 : Tree 12 := .split 3 0xa142a0427261 3 6 (112439500217778) box11156_13_gram1 box11156_13_gram66
private theorem box11156_13_gram0_checked : box11156_13_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_start = true :=
  Tree.checkToFrom_split_eq box11156_13_gram0_run box11156_13_gram0_left_eq box11156_13_gram0_right_eq box11156_13_gram1_checked box11156_13_gram66_checked

def box11156_13 : CoherenceTree 12 := .box box11156_13_gram0

theorem box11156_13_checked : box11156_13.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11156_13_gram0)
    box11156_13_start_eq box11156_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
