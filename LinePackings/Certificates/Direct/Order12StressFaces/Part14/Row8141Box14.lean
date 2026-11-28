module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram147
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.box8141_14_gram156

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8141_14_gram8 : Tree 12 := .split 0 0x0 1 7 (69101517994568) box8141_14_gram9 box8141_14_gram12
private theorem box8141_14_gram8_checked : box8141_14_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram8_run box8141_14_gram8_left_eq box8141_14_gram8_right_eq box8141_14_gram9_checked box8141_14_gram12_checked

def box8141_14_gram6 : Tree 12 := .split 5 0x8041b173907340717031 1 9 (104938386642691) box8141_14_gram7 box8141_14_gram8
private theorem box8141_14_gram6_checked : box8141_14_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram6_run box8141_14_gram6_left_eq box8141_14_gram6_right_eq box8141_14_gram7_checked box8141_14_gram8_checked

def box8141_14_gram4 : Tree 12 := .split 2 0xb198b194 1 7 (55660466082615) box8141_14_gram5 box8141_14_gram6
private theorem box8141_14_gram4_checked : box8141_14_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram4_run box8141_14_gram4_left_eq box8141_14_gram4_right_eq box8141_14_gram5_checked box8141_14_gram6_checked

def box8141_14_gram2 : Tree 12 := .split 4 0x96b776b996b73210 1 9 (85569654679453) box8141_14_gram3 box8141_14_gram4
private theorem box8141_14_gram2_checked : box8141_14_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram2_run box8141_14_gram2_left_eq box8141_14_gram2_right_eq box8141_14_gram3_checked box8141_14_gram4_checked

def box8141_14_gram48 : Tree 12 := .split 1 0x5194 1 7 (95349250444371) box8141_14_gram49 box8141_14_gram66
private theorem box8141_14_gram48_checked : box8141_14_gram48.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram48_run box8141_14_gram48_left_eq box8141_14_gram48_right_eq box8141_14_gram49_checked box8141_14_gram66_checked

def box8141_14_gram44 : Tree 12 := .split 5 0x90418041437140717031 1 9 (104938386642691) box8141_14_gram45 box8141_14_gram48
private theorem box8141_14_gram44_checked : box8141_14_gram44.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram44_run box8141_14_gram44_left_eq box8141_14_gram44_right_eq box8141_14_gram45_checked box8141_14_gram48_checked

def box8141_14_gram43 : Tree 12 := .split 2 0xb198b194 1 7 (108155930982222) box8141_14_gram44 box8141_14_gram69
private theorem box8141_14_gram43_checked : box8141_14_gram43.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram43_run box8141_14_gram43_left_eq box8141_14_gram43_right_eq box8141_14_gram44_checked box8141_14_gram69_checked

def box8141_14_gram41 : Tree 12 := .split 7 0x96b776b996b776b996b776b996b7 1 9 (85569654679453) box8141_14_gram42 box8141_14_gram43
private theorem box8141_14_gram41_checked : box8141_14_gram41.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram41_run box8141_14_gram41_left_eq box8141_14_gram41_right_eq box8141_14_gram42_checked box8141_14_gram43_checked

def box8141_14_gram1 : Tree 12 := .split 6 0x76b996b776b996b776b98194 1 7 (82542569906521) box8141_14_gram2 box8141_14_gram41
private theorem box8141_14_gram1_checked : box8141_14_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram1_run box8141_14_gram1_left_eq box8141_14_gram1_right_eq box8141_14_gram2_checked box8141_14_gram41_checked

def box8141_14_gram73 : Tree 12 := .split 0 0x0 1 9 (143675850569168) box8141_14_gram74 box8141_14_gram83
private theorem box8141_14_gram73_checked : box8141_14_gram73.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram73_run box8141_14_gram73_left_eq box8141_14_gram73_right_eq box8141_14_gram74_checked box8141_14_gram83_checked

def box8141_14_gram105 : Tree 12 := .split 1 0xb194 1 7 (63756637214737) box8141_14_gram106 box8141_14_gram123
private theorem box8141_14_gram105_checked : box8141_14_gram105.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram105_run box8141_14_gram105_left_eq box8141_14_gram105_right_eq box8141_14_gram106_checked box8141_14_gram123_checked

def box8141_14_gram104 : Tree 12 := .split 2 0xb1977031 1 9 (143675850569168) box8141_14_gram105 box8141_14_gram140
private theorem box8141_14_gram104_checked : box8141_14_gram104.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram104_run box8141_14_gram104_left_eq box8141_14_gram104_right_eq box8141_14_gram105_checked box8141_14_gram140_checked

def box8141_14_gram72 : Tree 12 := .split 1 0x5194 1 7 (52097212229395) box8141_14_gram73 box8141_14_gram104
private theorem box8141_14_gram72_checked : box8141_14_gram72.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram72_run box8141_14_gram72_left_eq box8141_14_gram72_right_eq box8141_14_gram73_checked box8141_14_gram104_checked

def box8141_14_gram71 : Tree 12 := .split 1 0x76b9 1 9 (163044582532407) box8141_14_gram72 box8141_14_gram147
private theorem box8141_14_gram71_checked : box8141_14_gram71.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram71_run box8141_14_gram71_left_eq box8141_14_gram71_right_eq box8141_14_gram72_checked box8141_14_gram147_checked

def box8141_14_gram70 : Tree 12 := .split 0 0x0 1 7 (75416062200080) box8141_14_gram71 box8141_14_gram156
private theorem box8141_14_gram70_checked : box8141_14_gram70.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram70_run box8141_14_gram70_left_eq box8141_14_gram70_right_eq box8141_14_gram71_checked box8141_14_gram156_checked

def box8141_14_gram0 : Tree 12 := .split 13 0xb39883744021214085ba87b985b9b49872949674a17491429042 1 9 (124307118605930) box8141_14_gram1 box8141_14_gram70
private theorem box8141_14_gram0_checked : box8141_14_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_start = true :=
  Tree.checkToFrom_split_eq box8141_14_gram0_run box8141_14_gram0_left_eq box8141_14_gram0_right_eq box8141_14_gram1_checked box8141_14_gram70_checked

def box8141_14 : CoherenceTree 12 := .box box8141_14_gram0

theorem box8141_14_checked : box8141_14.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box8141_14_gram0)
    box8141_14_start_eq box8141_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
