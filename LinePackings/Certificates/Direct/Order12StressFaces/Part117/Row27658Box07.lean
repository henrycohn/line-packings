module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.box27658_7_gram168

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_7_gram10 : Tree 12 := .split 0 0x0 1 7 (-129227262815586) box27658_7_gram11 box27658_7_gram18
private theorem box27658_7_gram10_checked : box27658_7_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram10_run box27658_7_gram10_left_eq box27658_7_gram10_right_eq box27658_7_gram11_checked box27658_7_gram18_checked

def box27658_7_gram4 : Tree 12 := .split 1 0x9574 0 7 (51288410796311) box27658_7_gram5 box27658_7_gram10
private theorem box27658_7_gram4_checked : box27658_7_gram4.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram4_run box27658_7_gram4_left_eq box27658_7_gram4_right_eq box27658_7_gram5_checked box27658_7_gram10_checked

def box27658_7_gram2 : Tree 12 := .split 13 0xb384321050212130321097402130321097419173327071307310 1 7 (-144509539697794) box27658_7_gram3 box27658_7_gram4
private theorem box27658_7_gram2_checked : box27658_7_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram2_run box27658_7_gram2_left_eq box27658_7_gram2_right_eq box27658_7_gram3_checked box27658_7_gram4_checked

def box27658_7_gram1 : Tree 12 := .split 2 0xa1759174 0 7 (81430220119842) box27658_7_gram2 box27658_7_gram39
private theorem box27658_7_gram1_checked : box27658_7_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram1_run box27658_7_gram1_left_eq box27658_7_gram1_right_eq box27658_7_gram2_checked box27658_7_gram39_checked

def box27658_7_gram53 : Tree 12 := .split 3 0x854154718071 0 7 (90177863805016) box27658_7_gram54 box27658_7_gram73
private theorem box27658_7_gram53_checked : box27658_7_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram53_run box27658_7_gram53_left_eq box27658_7_gram53_right_eq box27658_7_gram54_checked box27658_7_gram73_checked

def box27658_7_gram96 : Tree 12 := .split 3 0x854195745471 0 7 (90177863805016) box27658_7_gram97 box27658_7_gram102
private theorem box27658_7_gram96_checked : box27658_7_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram96_run box27658_7_gram96_left_eq box27658_7_gram96_right_eq box27658_7_gram97_checked box27658_7_gram102_checked

def box27658_7_gram52 : Tree 12 := .split 0 0x0 1 7 (-90745389818229) box27658_7_gram53 box27658_7_gram96
private theorem box27658_7_gram52_checked : box27658_7_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram52_run box27658_7_gram52_left_eq box27658_7_gram52_right_eq box27658_7_gram53_checked box27658_7_gram96_checked

def box27658_7_gram46 : Tree 12 := .split 0 0x0 0 7 (67167443027604) box27658_7_gram47 box27658_7_gram52
private theorem box27658_7_gram46_checked : box27658_7_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram46_run box27658_7_gram46_left_eq box27658_7_gram46_right_eq box27658_7_gram47_checked box27658_7_gram52_checked

def box27658_7_gram45 : Tree 12 := .split 0 0x0 1 7 (-67545793703079) box27658_7_gram46 box27658_7_gram123
private theorem box27658_7_gram45_checked : box27658_7_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram45_run box27658_7_gram45_left_eq box27658_7_gram45_right_eq box27658_7_gram46_checked box27658_7_gram123_checked

def box27658_7_gram135 : Tree 12 := .split 0 0x0 1 7 (-79145591760654) box27658_7_gram136 box27658_7_gram145
private theorem box27658_7_gram135_checked : box27658_7_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram134_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram135_run box27658_7_gram135_left_eq box27658_7_gram135_right_eq box27658_7_gram136_checked box27658_7_gram145_checked

def box27658_7_gram134 : Tree 12 := .split 5 0xb3848541435054715071 0 7 (136198705359841) box27658_7_gram135 box27658_7_gram166
private theorem box27658_7_gram134_checked : box27658_7_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram132_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram134_run box27658_7_gram134_left_eq box27658_7_gram134_right_eq box27658_7_gram135_checked box27658_7_gram166_checked

def box27658_7_gram132 : Tree 12 := .split 0 0x0 1 7 (-90745389818229) box27658_7_gram133 box27658_7_gram134
private theorem box27658_7_gram132_checked : box27658_7_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram131_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram132_run box27658_7_gram132_left_eq box27658_7_gram132_right_eq box27658_7_gram133_checked box27658_7_gram134_checked

def box27658_7_gram131 : Tree 12 := .split 0 0x0 0 7 (159209126137253) box27658_7_gram132 box27658_7_gram167
private theorem box27658_7_gram131_checked : box27658_7_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram130_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram131_run box27658_7_gram131_left_eq box27658_7_gram131_right_eq box27658_7_gram132_checked box27658_7_gram167_checked

def box27658_7_gram130 : Tree 12 := .split 0 0x0 1 7 (-67545793703079) box27658_7_gram131 box27658_7_gram168
private theorem box27658_7_gram130_checked : box27658_7_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram130_run box27658_7_gram130_left_eq box27658_7_gram130_right_eq box27658_7_gram131_checked box27658_7_gram168_checked

def box27658_7_gram44 : Tree 12 := .split 0 0x0 0 7 (113188284582429) box27658_7_gram45 box27658_7_gram130
private theorem box27658_7_gram44_checked : box27658_7_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram44_run box27658_7_gram44_left_eq box27658_7_gram44_right_eq box27658_7_gram45_checked box27658_7_gram130_checked

def box27658_7_gram0 : Tree 12 := .split 7 0x502121509784b1847653a1526152 1 7 (-113944985933378) box27658_7_gram1 box27658_7_gram44
private theorem box27658_7_gram0_checked : box27658_7_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_start = true :=
  Tree.checkToFrom_split_eq box27658_7_gram0_run box27658_7_gram0_left_eq box27658_7_gram0_right_eq box27658_7_gram1_checked box27658_7_gram44_checked

def box27658_7 : CoherenceTree 12 := .box box27658_7_gram0

theorem box27658_7_checked : box27658_7.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27658_7_gram0)
    box27658_7_start_eq box27658_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
