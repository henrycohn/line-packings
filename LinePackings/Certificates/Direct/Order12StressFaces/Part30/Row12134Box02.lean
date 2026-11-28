module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.box12134_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.box12134_2_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.box12134_2_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.box12134_2_gram122

/-! # Gram checks for row 12134 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_2_gram1 : Tree 12 := .split 2 0xb3985398 3 10 (-110324860391599) box12134_2_gram2 box12134_2_gram37
private theorem box12134_2_gram1_checked : box12134_2_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram1_run box12134_2_gram1_left_eq box12134_2_gram1_right_eq box12134_2_gram2_checked box12134_2_gram37_checked

def box12134_2_gram88 : Tree 12 := .split 0 0x0 3 10 (-110324860391599) box12134_2_gram89 box12134_2_gram122
private theorem box12134_2_gram88_checked : box12134_2_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram88_run box12134_2_gram88_left_eq box12134_2_gram88_right_eq box12134_2_gram89_checked box12134_2_gram122_checked

def box12134_2_gram0 : Tree 12 := .split 2 0x95b8b765 3 9 (110324860391599) box12134_2_gram1 box12134_2_gram88
private theorem box12134_2_gram0_checked : box12134_2_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_start = true :=
  Tree.checkToFrom_split_eq box12134_2_gram0_run box12134_2_gram0_left_eq box12134_2_gram0_right_eq box12134_2_gram1_checked box12134_2_gram88_checked

def box12134_2 : CoherenceTree 12 := .box box12134_2_gram0

theorem box12134_2_checked : box12134_2.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12134_2_gram0)
    box12134_2_start_eq box12134_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
