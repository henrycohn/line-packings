module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram197
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram240
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram261
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.box12133_13_gram304

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_13_gram29 : Tree 12 := .split 0 0x0 1 8 (76002818065444) box12133_13_gram30 box12133_13_gram41
private theorem box12133_13_gram29_checked : box12133_13_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram29_run box12133_13_gram29_left_eq box12133_13_gram29_right_eq box12133_13_gram30_checked box12133_13_gram41_checked

def box12133_13_gram3 : Tree 12 := .split 1 0x4081 1 10 (73001715535639) box12133_13_gram4 box12133_13_gram29
private theorem box12133_13_gram3_checked : box12133_13_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram3_run box12133_13_gram3_left_eq box12133_13_gram3_right_eq box12133_13_gram4_checked box12133_13_gram29_checked

def box12133_13_gram2 : Tree 12 := .split 0 0x0 4 8 (103107571433114) box12133_13_gram3 box12133_13_gram84
private theorem box12133_13_gram2_checked : box12133_13_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram2_run box12133_13_gram2_left_eq box12133_13_gram2_right_eq box12133_13_gram3_checked box12133_13_gram84_checked

def box12133_13_gram89 : Tree 12 := .split 1 0x9184 1 10 (50342003818983) box12133_13_gram90 box12133_13_gram113
private theorem box12133_13_gram89_checked : box12133_13_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram89_run box12133_13_gram89_left_eq box12133_13_gram89_right_eq box12133_13_gram90_checked box12133_13_gram113_checked

def box12133_13_gram88 : Tree 12 := .split 0 0x0 4 8 (65394931767721) box12133_13_gram89 box12133_13_gram134
private theorem box12133_13_gram88_checked : box12133_13_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram88_run box12133_13_gram88_left_eq box12133_13_gram88_right_eq box12133_13_gram89_checked box12133_13_gram134_checked

def box12133_13_gram163 : Tree 12 := .split 1 0xb498 1 10 (50342003818983) box12133_13_gram164 box12133_13_gram187
private theorem box12133_13_gram163_checked : box12133_13_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram151_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram163_run box12133_13_gram163_left_eq box12133_13_gram163_right_eq box12133_13_gram164_checked box12133_13_gram187_checked

def box12133_13_gram151 : Tree 12 := .split 1 0x8431 4 8 (68705863455967) box12133_13_gram152 box12133_13_gram163
private theorem box12133_13_gram151_checked : box12133_13_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram87_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram151_run box12133_13_gram151_left_eq box12133_13_gram151_right_eq box12133_13_gram152_checked box12133_13_gram163_checked

def box12133_13_gram87 : Tree 12 := .split 0 0x0 1 8 (164640929912196) box12133_13_gram88 box12133_13_gram151
private theorem box12133_13_gram87_checked : box12133_13_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram87_run box12133_13_gram87_left_eq box12133_13_gram87_right_eq box12133_13_gram88_checked box12133_13_gram151_checked

def box12133_13_gram196 : Tree 12 := .split 0 0x0 1 8 (164640929912196) box12133_13_gram197 box12133_13_gram240
private theorem box12133_13_gram196_checked : box12133_13_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram196_run box12133_13_gram196_left_eq box12133_13_gram196_right_eq box12133_13_gram197_checked box12133_13_gram240_checked

def box12133_13_gram86 : Tree 12 := .split 0 0x0 1 10 (73001715535639) box12133_13_gram87 box12133_13_gram196
private theorem box12133_13_gram86_checked : box12133_13_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram86_run box12133_13_gram86_left_eq box12133_13_gram86_right_eq box12133_13_gram87_checked box12133_13_gram196_checked

def box12133_13_gram85 : Tree 12 := .split 0 0x0 4 8 (103107571433114) box12133_13_gram86 box12133_13_gram261
private theorem box12133_13_gram85_checked : box12133_13_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram85_run box12133_13_gram85_left_eq box12133_13_gram85_right_eq box12133_13_gram86_checked box12133_13_gram261_checked

def box12133_13_gram1 : Tree 12 := .split 0 0x0 1 8 (120321873988820) box12133_13_gram2 box12133_13_gram85
private theorem box12133_13_gram1_checked : box12133_13_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram1_run box12133_13_gram1_left_eq box12133_13_gram1_right_eq box12133_13_gram2_checked box12133_13_gram85_checked

def box12133_13_gram262 : Tree 12 := .split 2 0x91a451a4 1 8 (120321873988820) box12133_13_gram263 box12133_13_gram304
private theorem box12133_13_gram262_checked : box12133_13_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram262_run box12133_13_gram262_left_eq box12133_13_gram262_right_eq box12133_13_gram263_checked box12133_13_gram304_checked

def box12133_13_gram0 : Tree 12 := .split 14 0x612021303210213032102130321021303210213084b987b3b083b173 1 10 (118321138968950) box12133_13_gram1 box12133_13_gram262
private theorem box12133_13_gram0_checked : box12133_13_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_start = true :=
  Tree.checkToFrom_split_eq box12133_13_gram0_run box12133_13_gram0_left_eq box12133_13_gram0_right_eq box12133_13_gram1_checked box12133_13_gram262_checked

def box12133_13 : CoherenceTree 12 := .box box12133_13_gram0

theorem box12133_13_checked : box12133_13.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12133_13_gram0)
    box12133_13_start_eq box12133_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
