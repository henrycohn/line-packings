module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12.box21110_12_gram86

/-! # Gram checks for row 21110 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_12_gram12 : Tree 12 := .split 13 0xa0519041a1549132a45154109273925373215321502171203210 0 7 (158843228177302) box21110_12_gram13 box21110_12_gram18
private theorem box21110_12_gram12_checked : box21110_12_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram12_run box21110_12_gram12_left_eq box21110_12_gram12_right_eq box21110_12_gram13_checked box21110_12_gram18_checked

def box21110_12_gram10 : Tree 12 := .split 0 0x0 1 2 (70784755447350) box21110_12_gram11 box21110_12_gram12
private theorem box21110_12_gram10_checked : box21110_12_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram10_run box21110_12_gram10_left_eq box21110_12_gram10_right_eq box21110_12_gram11_checked box21110_12_gram12_checked

def box21110_12_gram6 : Tree 12 := .split 15 0x215353215410321021535321502132102153532132102153532132102153 0 7 (148893763827035) box21110_12_gram7 box21110_12_gram10
private theorem box21110_12_gram6_checked : box21110_12_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_12_gram6_run box21110_12_gram6_left_eq box21110_12_gram6_right_eq box21110_12_gram7_checked box21110_12_gram10_checked

def box21110_12_gram5 : Tree 12 := .split 0 0x0 1 2 (85844007672361) box21110_12_gram6 box21110_12_gram25
private theorem box21110_12_gram5_checked : box21110_12_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_12_gram5_run box21110_12_gram5_left_eq box21110_12_gram5_right_eq box21110_12_gram6_checked box21110_12_gram25_checked

def box21110_12_gram38 : Tree 12 := .split 21 0x605265216140654360526521634061406052a051a1549054654396425410925353215021634042103210 0 7 (178742156877837) box21110_12_gram39 box21110_12_gram46
private theorem box21110_12_gram38_checked : box21110_12_gram38.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram38_run box21110_12_gram38_left_eq box21110_12_gram38_right_eq box21110_12_gram39_checked box21110_12_gram46_checked

def box21110_12_gram36 : Tree 12 := .split 0 0x0 1 2 (70784755447350) box21110_12_gram37 box21110_12_gram38
private theorem box21110_12_gram36_checked : box21110_12_gram36.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box21110_12_gram36_run box21110_12_gram36_left_eq box21110_12_gram36_right_eq box21110_12_gram37_checked box21110_12_gram38_checked

def box21110_12_gram53 : Tree 12 := .split 9 0x605284536543853263405410532150213210 0 7 (198641085578372) box21110_12_gram54 box21110_12_gram59
private theorem box21110_12_gram53_checked : box21110_12_gram53.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram53_run box21110_12_gram53_left_eq box21110_12_gram53_right_eq box21110_12_gram54_checked box21110_12_gram59_checked

def box21110_12_gram51 : Tree 12 := .split 0 0x0 1 2 (70784755447350) box21110_12_gram52 box21110_12_gram53
private theorem box21110_12_gram51_checked : box21110_12_gram51.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram51_run box21110_12_gram51_left_eq box21110_12_gram51_right_eq box21110_12_gram52_checked box21110_12_gram53_checked

def box21110_12_gram35 : Tree 12 := .split 13 0x2153532132102153532132102153532132102153532132102153 0 7 (188691621228105) box21110_12_gram36 box21110_12_gram51
private theorem box21110_12_gram35_checked : box21110_12_gram35.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box21110_12_gram35_run box21110_12_gram35_left_eq box21110_12_gram35_right_eq box21110_12_gram36_checked box21110_12_gram51_checked

def box21110_12_gram78 : Tree 12 := .split 1 0x7320 1 2 (95883614723399) box21110_12_gram79 box21110_12_gram86
private theorem box21110_12_gram78_checked : box21110_12_gram78.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram78_run box21110_12_gram78_left_eq box21110_12_gram78_right_eq box21110_12_gram79_checked box21110_12_gram86_checked

def box21110_12_gram66 : Tree 12 := .split 11 0x65402130541032108421502121304210321021303210 0 7 (188691621228105) box21110_12_gram67 box21110_12_gram78
private theorem box21110_12_gram66_checked : box21110_12_gram66.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram66_run box21110_12_gram66_left_eq box21110_12_gram66_right_eq box21110_12_gram67_checked box21110_12_gram78_checked

def box21110_12_gram34 : Tree 12 := .split 0 0x0 1 2 (85844007672361) box21110_12_gram35 box21110_12_gram66
private theorem box21110_12_gram34_checked : box21110_12_gram34.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram34_run box21110_12_gram34_left_eq box21110_12_gram34_right_eq box21110_12_gram35_checked box21110_12_gram66_checked

def box21110_12_gram4 : Tree 12 := .split 4 0x2130321021532130 0 7 (168792692527570) box21110_12_gram5 box21110_12_gram34
private theorem box21110_12_gram4_checked : box21110_12_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_12_gram4_run box21110_12_gram4_left_eq box21110_12_gram4_right_eq box21110_12_gram5_checked box21110_12_gram34_checked

def box21110_12_gram0 : Tree 12 := .split 5 0x90438531614054206310 0 7 (128994835126500) box21110_12_gram1 box21110_12_gram4
private theorem box21110_12_gram0_checked : box21110_12_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_12_start = true :=
  Tree.checkToFrom_split_eq box21110_12_gram0_run box21110_12_gram0_left_eq box21110_12_gram0_right_eq box21110_12_gram1_checked box21110_12_gram4_checked

def box21110_12 : CoherenceTree 12 := .box box21110_12_gram0

theorem box21110_12_checked : box21110_12.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21110_12_gram0)
    box21110_12_start_eq box21110_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
