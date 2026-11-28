module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram158
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram248
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram269
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram271
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.box12133_14_gram310

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_14_gram43 : Tree 12 := .split 0 0x0 4 8 (66341232893706) box12133_14_gram44 box12133_14_gram81
private theorem box12133_14_gram43_checked : box12133_14_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram43_run box12133_14_gram43_left_eq box12133_14_gram43_right_eq box12133_14_gram44_checked box12133_14_gram81_checked

def box12133_14_gram31 : Tree 12 := .split 0 0x0 1 8 (76870494558632) box12133_14_gram32 box12133_14_gram43
private theorem box12133_14_gram31_checked : box12133_14_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram31_run box12133_14_gram31_left_eq box12133_14_gram31_right_eq box12133_14_gram32_checked box12133_14_gram43_checked

def box12133_14_gram3 : Tree 12 := .split 1 0x4081 1 10 (73916127129659) box12133_14_gram4 box12133_14_gram31
private theorem box12133_14_gram3_checked : box12133_14_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram3_run box12133_14_gram3_left_eq box12133_14_gram3_right_eq box12133_14_gram4_checked box12133_14_gram31_checked

def box12133_14_gram2 : Tree 12 := .split 0 0x0 4 8 (103904103528703) box12133_14_gram3 box12133_14_gram88
private theorem box12133_14_gram2_checked : box12133_14_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram2_run box12133_14_gram2_left_eq box12133_14_gram2_right_eq box12133_14_gram3_checked box12133_14_gram88_checked

def box12133_14_gram92 : Tree 12 := .split 0 0x0 4 8 (66341232893706) box12133_14_gram93 box12133_14_gram140
private theorem box12133_14_gram92_checked : box12133_14_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram92_run box12133_14_gram92_left_eq box12133_14_gram92_right_eq box12133_14_gram93_checked box12133_14_gram140_checked

def box12133_14_gram170 : Tree 12 := .split 1 0x42a1 1 8 (187252933878527) box12133_14_gram171 box12133_14_gram184
private theorem box12133_14_gram170_checked : box12133_14_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram169_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram170_run box12133_14_gram170_left_eq box12133_14_gram170_right_eq box12133_14_gram171_checked box12133_14_gram184_checked

def box12133_14_gram169 : Tree 12 := .split 1 0xb498 1 10 (51347244694184) box12133_14_gram170 box12133_14_gram195
private theorem box12133_14_gram169_checked : box12133_14_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram157_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram169_run box12133_14_gram169_left_eq box12133_14_gram169_right_eq box12133_14_gram170_checked box12133_14_gram195_checked

def box12133_14_gram157 : Tree 12 := .split 1 0x8431 4 8 (69531806080851) box12133_14_gram158 box12133_14_gram169
private theorem box12133_14_gram157_checked : box12133_14_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram157_run box12133_14_gram157_left_eq box12133_14_gram157_right_eq box12133_14_gram158_checked box12133_14_gram169_checked

def box12133_14_gram91 : Tree 12 := .split 0 0x0 1 8 (165176446014548) box12133_14_gram92 box12133_14_gram157
private theorem box12133_14_gram91_checked : box12133_14_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram91_run box12133_14_gram91_left_eq box12133_14_gram91_right_eq box12133_14_gram92_checked box12133_14_gram157_checked

def box12133_14_gram204 : Tree 12 := .split 0 0x0 1 8 (165176446014548) box12133_14_gram205 box12133_14_gram248
private theorem box12133_14_gram204_checked : box12133_14_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram204_run box12133_14_gram204_left_eq box12133_14_gram204_right_eq box12133_14_gram205_checked box12133_14_gram248_checked

def box12133_14_gram90 : Tree 12 := .split 0 0x0 1 10 (73916127129659) box12133_14_gram91 box12133_14_gram204
private theorem box12133_14_gram90_checked : box12133_14_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram90_run box12133_14_gram90_left_eq box12133_14_gram90_right_eq box12133_14_gram91_checked box12133_14_gram204_checked

def box12133_14_gram89 : Tree 12 := .split 0 0x0 4 8 (103904103528703) box12133_14_gram90 box12133_14_gram269
private theorem box12133_14_gram89_checked : box12133_14_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram89_run box12133_14_gram89_left_eq box12133_14_gram89_right_eq box12133_14_gram90_checked box12133_14_gram269_checked

def box12133_14_gram1 : Tree 12 := .split 0 0x0 1 8 (121023470286590) box12133_14_gram2 box12133_14_gram89
private theorem box12133_14_gram1_checked : box12133_14_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram1_run box12133_14_gram1_left_eq box12133_14_gram1_right_eq box12133_14_gram2_checked box12133_14_gram89_checked

def box12133_14_gram270 : Tree 12 := .split 2 0x91a451a4 1 8 (121023470286590) box12133_14_gram271 box12133_14_gram310
private theorem box12133_14_gram270_checked : box12133_14_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram270_run box12133_14_gram270_left_eq box12133_14_gram270_right_eq box12133_14_gram271_checked box12133_14_gram310_checked

def box12133_14_gram0 : Tree 12 := .split 17 0x612021303210213032102130321021303210213032102130321084b987b3b083b173 1 10 (119053892000608) box12133_14_gram1 box12133_14_gram270
private theorem box12133_14_gram0_checked : box12133_14_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_start = true :=
  Tree.checkToFrom_split_eq box12133_14_gram0_run box12133_14_gram0_left_eq box12133_14_gram0_right_eq box12133_14_gram1_checked box12133_14_gram270_checked

def box12133_14 : CoherenceTree 12 := .box box12133_14_gram0

theorem box12133_14_checked : box12133_14.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12133_14_gram0)
    box12133_14_start_eq box12133_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
