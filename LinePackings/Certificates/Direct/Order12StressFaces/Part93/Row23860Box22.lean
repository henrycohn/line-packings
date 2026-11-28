module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.box23860_22_gram124

/-! # Gram checks for row 23860 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_22_gram7 : Tree 12 := .split 0 0x0 1 11 (81218843749218) box23860_22_gram8 box23860_22_gram19
private theorem box23860_22_gram7_checked : box23860_22_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram7_run box23860_22_gram7_left_eq box23860_22_gram7_right_eq box23860_22_gram8_checked box23860_22_gram19_checked

def box23860_22_gram30 : Tree 12 := .split 1 0x9530 1 11 (81218843749218) box23860_22_gram31 box23860_22_gram42
private theorem box23860_22_gram30_checked : box23860_22_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram30_run box23860_22_gram30_left_eq box23860_22_gram30_right_eq box23860_22_gram31_checked box23860_22_gram42_checked

def box23860_22_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (187560549554205) box23860_22_gram7 box23860_22_gram30
private theorem box23860_22_gram6_checked : box23860_22_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram6_run box23860_22_gram6_left_eq box23860_22_gram6_right_eq box23860_22_gram7_checked box23860_22_gram30_checked

def box23860_22_gram73 : Tree 12 := .split 0 0x0 1 11 (103507993086866) box23860_22_gram74 box23860_22_gram89
private theorem box23860_22_gram73_checked : box23860_22_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram57_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram73_run box23860_22_gram73_left_eq box23860_22_gram73_right_eq box23860_22_gram74_checked box23860_22_gram89_checked

def box23860_22_gram57 : Tree 12 := .split 1 0x4381 0 5 (187560549554205) box23860_22_gram58 box23860_22_gram73
private theorem box23860_22_gram57_checked : box23860_22_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram57_run box23860_22_gram57_left_eq box23860_22_gram57_right_eq box23860_22_gram58_checked box23860_22_gram73_checked

def box23860_22_gram5 : Tree 12 := .split 0 0x0 1 11 (92363418418042) box23860_22_gram6 box23860_22_gram57
private theorem box23860_22_gram5_checked : box23860_22_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram5_run box23860_22_gram5_left_eq box23860_22_gram5_right_eq box23860_22_gram6_checked box23860_22_gram57_checked

def box23860_22_gram3 : Tree 12 := .split 0 0x0 0 5 (167084703040170) box23860_22_gram4 box23860_22_gram5
private theorem box23860_22_gram3_checked : box23860_22_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram3_run box23860_22_gram3_left_eq box23860_22_gram3_right_eq box23860_22_gram4_checked box23860_22_gram5_checked

def box23860_22_gram1 : Tree 12 := .split 6 0x502121303210215321303210 1 11 (70074269080394) box23860_22_gram2 box23860_22_gram3
private theorem box23860_22_gram1_checked : box23860_22_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram1_run box23860_22_gram1_left_eq box23860_22_gram1_right_eq box23860_22_gram2_checked box23860_22_gram3_checked

def box23860_22_gram99 : Tree 12 := .split 0 0x0 1 11 (136941717093339) box23860_22_gram100 box23860_22_gram117
private theorem box23860_22_gram99_checked : box23860_22_gram99.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram97_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram99_run box23860_22_gram99_left_eq box23860_22_gram99_right_eq box23860_22_gram100_checked box23860_22_gram117_checked

def box23860_22_gram97 : Tree 12 := .split 0 0x0 0 5 (167084703040170) box23860_22_gram98 box23860_22_gram99
private theorem box23860_22_gram97_checked : box23860_22_gram97.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram96_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram97_run box23860_22_gram97_left_eq box23860_22_gram97_right_eq box23860_22_gram98_checked box23860_22_gram99_checked

def box23860_22_gram96 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (159230866430988) box23860_22_gram97 box23860_22_gram124
private theorem box23860_22_gram96_checked : box23860_22_gram96.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram96_run box23860_22_gram96_left_eq box23860_22_gram96_right_eq box23860_22_gram97_checked box23860_22_gram124_checked

def box23860_22_gram0 : Tree 12 := .split 7 0x215321303210b185215321303210 1 11 (114652567755691) box23860_22_gram1 box23860_22_gram96
private theorem box23860_22_gram0_checked : box23860_22_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_start = true :=
  Tree.checkToFrom_split_eq box23860_22_gram0_run box23860_22_gram0_left_eq box23860_22_gram0_right_eq box23860_22_gram1_checked box23860_22_gram96_checked

def box23860_22 : CoherenceTree 12 := .box box23860_22_gram0

theorem box23860_22_checked : box23860_22.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (207851678114774, 208036396068240) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208036396068240)) (t := box23860_22_gram0)
    box23860_22_start_eq box23860_22_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
