module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.box27688_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.box27688_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.box27688_13_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.box27688_13_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.box27688_13_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.box27688_13_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.box27688_13_gram106

/-! # Gram checks for row 27688 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27688_13_gram37 : Tree 12 := .split 0 0x0 3 7 (46538611935024) box27688_13_gram38 box27688_13_gram57
private theorem box27688_13_gram37_checked : box27688_13_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram37_run box27688_13_gram37_left_eq box27688_13_gram37_right_eq box27688_13_gram38_checked box27688_13_gram57_checked

def box27688_13_gram17 : Tree 12 := .split 0 0x0 1 7 (-93328210768595) box27688_13_gram18 box27688_13_gram37
private theorem box27688_13_gram17_checked : box27688_13_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram17_run box27688_13_gram17_left_eq box27688_13_gram17_right_eq box27688_13_gram18_checked box27688_13_gram37_checked

def box27688_13_gram16 : Tree 12 := .split 0 0x0 3 7 (65394931767721) box27688_13_gram17 box27688_13_gram68
private theorem box27688_13_gram16_checked : box27688_13_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram16_run box27688_13_gram16_left_eq box27688_13_gram16_right_eq box27688_13_gram17_checked box27688_13_gram68_checked

def box27688_13_gram15 : Tree 12 := .split 0 0x0 1 7 (-71446237879839) box27688_13_gram16 box27688_13_gram75
private theorem box27688_13_gram15_checked : box27688_13_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram15_run box27688_13_gram15_left_eq box27688_13_gram15_right_eq box27688_13_gram16_checked box27688_13_gram75_checked

def box27688_13_gram14 : Tree 12 := .split 0 0x0 3 7 (103107571433114) box27688_13_gram15 box27688_13_gram106
private theorem box27688_13_gram14_checked : box27688_13_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram14_run box27688_13_gram14_left_eq box27688_13_gram14_right_eq box27688_13_gram15_checked box27688_13_gram106_checked

def box27688_13_gram0 : Tree 12 := .split 11 0x321097b476b243512130321073a8a4b792b7b2765481 1 7 (-115210183657350) box27688_13_gram1 box27688_13_gram14
private theorem box27688_13_gram0_checked : box27688_13_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_start = true :=
  Tree.checkToFrom_split_eq box27688_13_gram0_run box27688_13_gram0_left_eq box27688_13_gram0_right_eq box27688_13_gram1_checked box27688_13_gram14_checked

def box27688_13 : CoherenceTree 12 := .box box27688_13_gram0

theorem box27688_13_checked : box27688_13.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27688_13_gram0)
    box27688_13_start_eq box27688_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
