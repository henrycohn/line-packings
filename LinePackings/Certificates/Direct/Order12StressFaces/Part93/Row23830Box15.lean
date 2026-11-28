module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.box23830_15_gram160

/-! # Gram checks for row 23830 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23830_15_gram6 : Tree 12 := .split 0 0x0 1 11 (92944708016892) box23830_15_gram7 box23830_15_gram28
private theorem box23830_15_gram6_checked : box23830_15_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram6_run box23830_15_gram6_left_eq box23830_15_gram6_right_eq box23830_15_gram7_checked box23830_15_gram28_checked

def box23830_15_gram66 : Tree 12 := .split 1 0x5310 1 11 (82433318673010) box23830_15_gram67 box23830_15_gram74
private theorem box23830_15_gram66_checked : box23830_15_gram66.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram66_run box23830_15_gram66_left_eq box23830_15_gram66_right_eq box23830_15_gram67_checked box23830_15_gram74_checked

def box23830_15_gram54 : Tree 12 := .split 0 0x0 0 5 (198955038082296) box23830_15_gram55 box23830_15_gram66
private theorem box23830_15_gram54_checked : box23830_15_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram54_run box23830_15_gram54_left_eq box23830_15_gram54_right_eq box23830_15_gram55_checked box23830_15_gram66_checked

def box23830_15_gram97 : Tree 12 := .split 6 0x802182532153325021505310 1 11 (103456097360774) box23830_15_gram98 box23830_15_gram105
private theorem box23830_15_gram97_checked : box23830_15_gram97.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram97_run box23830_15_gram97_left_eq box23830_15_gram97_right_eq box23830_15_gram98_checked box23830_15_gram105_checked

def box23830_15_gram81 : Tree 12 := .split 0 0x0 0 5 (198955038082296) box23830_15_gram82 box23830_15_gram97
private theorem box23830_15_gram81_checked : box23830_15_gram81.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram81_run box23830_15_gram81_left_eq box23830_15_gram81_right_eq box23830_15_gram82_checked box23830_15_gram97_checked

def box23830_15_gram53 : Tree 12 := .split 0 0x0 1 11 (92944708016892) box23830_15_gram54 box23830_15_gram81
private theorem box23830_15_gram53_checked : box23830_15_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram53_run box23830_15_gram53_left_eq box23830_15_gram53_right_eq box23830_15_gram54_checked box23830_15_gram81_checked

def box23830_15_gram5 : Tree 12 := .split 0 0x0 0 5 (188211218515153) box23830_15_gram6 box23830_15_gram53
private theorem box23830_15_gram5_checked : box23830_15_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram5_run box23830_15_gram5_left_eq box23830_15_gram5_right_eq box23830_15_gram6_checked box23830_15_gram53_checked

def box23830_15_gram3 : Tree 12 := .split 0 0x0 1 11 (71921929329129) box23830_15_gram4 box23830_15_gram5
private theorem box23830_15_gram3_checked : box23830_15_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram3_run box23830_15_gram3_left_eq box23830_15_gram3_right_eq box23830_15_gram4_checked box23830_15_gram5_checked

def box23830_15_gram1 : Tree 12 := .split 7 0x5021213032102153213032102153 0 5 (166723579380867) box23830_15_gram2 box23830_15_gram3
private theorem box23830_15_gram1_checked : box23830_15_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram1_run box23830_15_gram1_left_eq box23830_15_gram1_right_eq box23830_15_gram2_checked box23830_15_gram3_checked

def box23830_15_gram115 : Tree 12 := .split 0 0x0 0 5 (188211218515153) box23830_15_gram116 box23830_15_gram133
private theorem box23830_15_gram115_checked : box23830_15_gram115.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram115_run box23830_15_gram115_left_eq box23830_15_gram115_right_eq box23830_15_gram116_checked box23830_15_gram133_checked

def box23830_15_gram114 : Tree 12 := .split 0 0x0 1 11 (156013044080183) box23830_15_gram115 box23830_15_gram160
private theorem box23830_15_gram114_checked : box23830_15_gram114.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram114_run box23830_15_gram114_left_eq box23830_15_gram114_right_eq box23830_15_gram115_checked box23830_15_gram160_checked

def box23830_15_gram112 : Tree 12 := .split 9 0x50212130321021303210a1b4215398b13210 0 5 (166723579380867) box23830_15_gram113 box23830_15_gram114
private theorem box23830_15_gram112_checked : box23830_15_gram112.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram112_run box23830_15_gram112_left_eq box23830_15_gram112_right_eq box23830_15_gram113_checked box23830_15_gram114_checked

def box23830_15_gram0 : Tree 12 := .split 8 0x80515021213032102185439061402130 1 11 (113967486704656) box23830_15_gram1 box23830_15_gram112
private theorem box23830_15_gram0_checked : box23830_15_gram0.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_start = true :=
  Tree.checkToFrom_split_eq box23830_15_gram0_run box23830_15_gram0_left_eq box23830_15_gram0_right_eq box23830_15_gram1_checked box23830_15_gram112_checked

def box23830_15 : CoherenceTree 12 := .box box23830_15_gram0

theorem box23830_15_checked : box23830_15.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23830Pattern) (s := row23830Orientation.signs) (cuts := row23830Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23830_15_gram0)
    box23830_15_start_eq box23830_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
