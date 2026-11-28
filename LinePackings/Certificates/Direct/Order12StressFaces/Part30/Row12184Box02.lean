module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.box12184_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.box12184_2_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.box12184_2_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.box12184_2_gram30

/-! # Gram checks for row 12184 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_2_gram18 : Tree 12 := .split 0 0x0 0 5 (157610525625455) box12184_2_gram19 box12184_2_gram30
private theorem box12184_2_gram18_checked : box12184_2_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram18_run box12184_2_gram18_left_eq box12184_2_gram18_right_eq box12184_2_gram19_checked box12184_2_gram30_checked

def box12184_2_gram6 : Tree 12 := .split 3 0xa05260525120 0 7 (112690954108126) box12184_2_gram7 box12184_2_gram18
private theorem box12184_2_gram6_checked : box12184_2_gram6.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram6_run box12184_2_gram6_left_eq box12184_2_gram6_right_eq box12184_2_gram7_checked box12184_2_gram18_checked

def box12184_2_gram0 : Tree 12 := .split 10 0x3210a2b5b26565b221303210213086b953a782b6 0 5 (110324860391599) box12184_2_gram1 box12184_2_gram6
private theorem box12184_2_gram0_checked : box12184_2_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_start = true :=
  Tree.checkToFrom_split_eq box12184_2_gram0_run box12184_2_gram0_left_eq box12184_2_gram0_right_eq box12184_2_gram1_checked box12184_2_gram6_checked

def box12184_2 : CoherenceTree 12 := .box box12184_2_gram0

theorem box12184_2_checked : box12184_2.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12184_2_gram0)
    box12184_2_start_eq box12184_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
