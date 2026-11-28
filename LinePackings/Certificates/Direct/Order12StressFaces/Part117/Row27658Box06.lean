module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.box27658_6_gram164

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_6_gram8 : Tree 12 := .split 1 0x8071 1 7 (-129107689231438) box27658_6_gram9 box27658_6_gram16
private theorem box27658_6_gram8_checked : box27658_6_gram8.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram8_run box27658_6_gram8_left_eq box27658_6_gram8_right_eq box27658_6_gram9_checked box27658_6_gram16_checked

def box27658_6_gram4 : Tree 12 := .split 2 0x95405471 0 7 (50807183485078) box27658_6_gram5 box27658_6_gram8
private theorem box27658_6_gram4_checked : box27658_6_gram4.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram4_run box27658_6_gram4_left_eq box27658_6_gram4_right_eq box27658_6_gram5_checked box27658_6_gram8_checked

def box27658_6_gram2 : Tree 12 := .split 9 0x321050212130321021303210213032707130 1 7 (-144996357176364) box27658_6_gram3 box27658_6_gram4
private theorem box27658_6_gram2_checked : box27658_6_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram2_run box27658_6_gram2_left_eq box27658_6_gram2_right_eq box27658_6_gram3_checked box27658_6_gram4_checked

def box27658_6_gram1 : Tree 12 := .split 0 0x0 0 7 (81550258884179) box27658_6_gram2 box27658_6_gram35
private theorem box27658_6_gram1_checked : box27658_6_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram1_run box27658_6_gram1_left_eq box27658_6_gram1_right_eq box27658_6_gram2_checked box27658_6_gram35_checked

def box27658_6_gram51 : Tree 12 := .split 0 0x0 0 7 (89815473589112) box27658_6_gram52 box27658_6_gram69
private theorem box27658_6_gram51_checked : box27658_6_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram51_run box27658_6_gram51_left_eq box27658_6_gram51_right_eq box27658_6_gram52_checked box27658_6_gram69_checked

def box27658_6_gram92 : Tree 12 := .split 1 0x5471 0 7 (89815473589112) box27658_6_gram93 box27658_6_gram98
private theorem box27658_6_gram92_checked : box27658_6_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram92_run box27658_6_gram92_left_eq box27658_6_gram92_right_eq box27658_6_gram93_checked box27658_6_gram98_checked

def box27658_6_gram50 : Tree 12 := .split 0 0x0 1 7 (-89930292986378) box27658_6_gram51 box27658_6_gram92
private theorem box27658_6_gram50_checked : box27658_6_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram50_run box27658_6_gram50_left_eq box27658_6_gram50_right_eq box27658_6_gram51_checked box27658_6_gram92_checked

def box27658_6_gram44 : Tree 12 := .split 0 0x0 0 7 (66565018421401) box27658_6_gram45 box27658_6_gram50
private theorem box27658_6_gram44_checked : box27658_6_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram44_run box27658_6_gram44_left_eq box27658_6_gram44_right_eq box27658_6_gram45_checked box27658_6_gram50_checked

def box27658_6_gram43 : Tree 12 := .split 0 0x0 1 7 (-66641564686245) box27658_6_gram44 box27658_6_gram117
private theorem box27658_6_gram43_checked : box27658_6_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram43_run box27658_6_gram43_left_eq box27658_6_gram43_right_eq box27658_6_gram44_checked box27658_6_gram117_checked

def box27658_6_gram129 : Tree 12 := .split 0 0x0 1 7 (-78285928836312) box27658_6_gram130 box27658_6_gram139
private theorem box27658_6_gram129_checked : box27658_6_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram128_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram129_run box27658_6_gram129_left_eq box27658_6_gram129_right_eq box27658_6_gram130_checked box27658_6_gram139_checked

def box27658_6_gram128 : Tree 12 := .split 6 0xb38485414350547143715071 0 7 (136316383924535) box27658_6_gram129 box27658_6_gram160
private theorem box27658_6_gram128_checked : box27658_6_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram124_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram128_run box27658_6_gram128_left_eq box27658_6_gram128_right_eq box27658_6_gram129_checked box27658_6_gram160_checked

def box27658_6_gram124 : Tree 12 := .split 0 0x0 1 7 (-89930292986378) box27658_6_gram125 box27658_6_gram128
private theorem box27658_6_gram124_checked : box27658_6_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram123_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram124_run box27658_6_gram124_left_eq box27658_6_gram124_right_eq box27658_6_gram125_checked box27658_6_gram128_checked

def box27658_6_gram123 : Tree 12 := .split 1 0x8071 0 7 (159566839092247) box27658_6_gram124 box27658_6_gram163
private theorem box27658_6_gram123_checked : box27658_6_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram122_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram123_run box27658_6_gram123_left_eq box27658_6_gram123_right_eq box27658_6_gram124_checked box27658_6_gram163_checked

def box27658_6_gram122 : Tree 12 := .split 0 0x0 1 7 (-66641564686245) box27658_6_gram123 box27658_6_gram164
private theorem box27658_6_gram122_checked : box27658_6_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram122_run box27658_6_gram122_left_eq box27658_6_gram122_right_eq box27658_6_gram123_checked box27658_6_gram164_checked

def box27658_6_gram42 : Tree 12 := .split 0 0x0 0 7 (113065928756824) box27658_6_gram43 box27658_6_gram122
private theorem box27658_6_gram42_checked : box27658_6_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram42_run box27658_6_gram42_left_eq box27658_6_gram42_right_eq box27658_6_gram43_checked box27658_6_gram122_checked

def box27658_6_gram0 : Tree 12 := .split 8 0xb384b18495637653a152615243909140 1 7 (-113219021286511) box27658_6_gram1 box27658_6_gram42
private theorem box27658_6_gram0_checked : box27658_6_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_start = true :=
  Tree.checkToFrom_split_eq box27658_6_gram0_run box27658_6_gram0_left_eq box27658_6_gram0_right_eq box27658_6_gram1_checked box27658_6_gram42_checked

def box27658_6 : CoherenceTree 12 := .box box27658_6_gram0

theorem box27658_6_checked : box27658_6.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27658_6_gram0)
    box27658_6_start_eq box27658_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
