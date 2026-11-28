module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.box27034_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.box27034_2_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.box27034_2_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.box27034_2_gram186
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.box27034_2_gram269
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.box27034_2_gram311
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.box27034_2_gram382

/-! # Gram checks for row 27034 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_2_gram1 : Tree 12 := .split 0 0x0 0 11 (-81267490800133) box27034_2_gram2 box27034_2_gram7
private theorem box27034_2_gram1_checked : box27034_2_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram1_run box27034_2_gram1_left_eq box27034_2_gram1_right_eq box27034_2_gram2_checked box27034_2_gram7_checked

def box27034_2_gram185 : Tree 12 := .split 1 0x6120 4 6 (-110324860391599) box27034_2_gram186 box27034_2_gram269
private theorem box27034_2_gram185_checked : box27034_2_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram97_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram185_run box27034_2_gram185_left_eq box27034_2_gram185_right_eq box27034_2_gram186_checked box27034_2_gram269_checked

def box27034_2_gram97 : Tree 12 := .split 0 0x0 0 6 (110324860391599) box27034_2_gram98 box27034_2_gram185
private theorem box27034_2_gram97_checked : box27034_2_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram96_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram97_run box27034_2_gram97_left_eq box27034_2_gram97_right_eq box27034_2_gram98_checked box27034_2_gram185_checked

def box27034_2_gram310 : Tree 12 := .split 0 0x0 0 6 (110324860391599) box27034_2_gram311 box27034_2_gram382
private theorem box27034_2_gram310_checked : box27034_2_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram96_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram310_run box27034_2_gram310_left_eq box27034_2_gram310_right_eq box27034_2_gram311_checked box27034_2_gram382_checked

def box27034_2_gram96 : Tree 12 := .split 0 0x0 0 11 (109508296972830) box27034_2_gram97 box27034_2_gram310
private theorem box27034_2_gram96_checked : box27034_2_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram96_run box27034_2_gram96_left_eq box27034_2_gram96_right_eq box27034_2_gram97_checked box27034_2_gram310_checked

def box27034_2_gram0 : Tree 12 := .split 9 0x321042302130321021303210213032102130 0 11 (14120403086349) box27034_2_gram1 box27034_2_gram96
private theorem box27034_2_gram0_checked : box27034_2_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_start = true :=
  Tree.checkToFrom_split_eq box27034_2_gram0_run box27034_2_gram0_left_eq box27034_2_gram0_right_eq box27034_2_gram1_checked box27034_2_gram96_checked

def box27034_2 : CoherenceTree 12 := .box box27034_2_gram0

theorem box27034_2_checked : box27034_2.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27034_2_gram0)
    box27034_2_start_eq box27034_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
