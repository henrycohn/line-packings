module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.box21998_14_gram136

/-! # Gram checks for row 21998 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_14_gram24 : Tree 12 := .split 0 0x0 0 8 (185462503635066) box21998_14_gram25 box21998_14_gram40
private theorem box21998_14_gram24_checked : box21998_14_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram24_run box21998_14_gram24_left_eq box21998_14_gram24_right_eq box21998_14_gram25_checked box21998_14_gram40_checked

def box21998_14_gram60 : Tree 12 := .split 4 0x7190978373827082 0 8 (198291177810516) box21998_14_gram61 box21998_14_gram68
private theorem box21998_14_gram60_checked : box21998_14_gram60.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram60_run box21998_14_gram60_left_eq box21998_14_gram60_right_eq box21998_14_gram61_checked box21998_14_gram68_checked

def box21998_14_gram81 : Tree 12 := .split 11 0x76919781719097817190619091309083708281308410 2 8 (105845945101075) box21998_14_gram82 box21998_14_gram89
private theorem box21998_14_gram81_checked : box21998_14_gram81.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram81_run box21998_14_gram81_left_eq box21998_14_gram81_right_eq box21998_14_gram82_checked box21998_14_gram89_checked

def box21998_14_gram73 : Tree 12 := .split 2 0x97837382 0 8 (198291177810516) box21998_14_gram74 box21998_14_gram81
private theorem box21998_14_gram73_checked : box21998_14_gram73.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram73_run box21998_14_gram73_left_eq box21998_14_gram73_right_eq box21998_14_gram74_checked box21998_14_gram81_checked

def box21998_14_gram59 : Tree 12 := .split 1 0x9180 2 8 (95747882748493) box21998_14_gram60 box21998_14_gram73
private theorem box21998_14_gram59_checked : box21998_14_gram59.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram59_run box21998_14_gram59_left_eq box21998_14_gram59_right_eq box21998_14_gram60_checked box21998_14_gram73_checked

def box21998_14_gram43 : Tree 12 := .split 0 0x0 0 8 (187252933878527) box21998_14_gram44 box21998_14_gram59
private theorem box21998_14_gram43_checked : box21998_14_gram43.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram43_run box21998_14_gram43_left_eq box21998_14_gram43_right_eq box21998_14_gram44_checked box21998_14_gram59_checked

def box21998_14_gram23 : Tree 12 := .split 2 0x71208230 2 8 (75551758043328) box21998_14_gram24 box21998_14_gram43
private theorem box21998_14_gram23_checked : box21998_14_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram23_run box21998_14_gram23_left_eq box21998_14_gram23_right_eq box21998_14_gram24_checked box21998_14_gram43_checked

def box21998_14_gram3 : Tree 12 := .split 1 0x9283 0 8 (165176446014548) box21998_14_gram4 box21998_14_gram23
private theorem box21998_14_gram3_checked : box21998_14_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram3_run box21998_14_gram3_left_eq box21998_14_gram3_right_eq box21998_14_gram4_checked box21998_14_gram23_checked

def box21998_14_gram124 : Tree 12 := .split 7 0xa941946071852185718285212180 0 8 (203810299776511) box21998_14_gram125 box21998_14_gram128
private theorem box21998_14_gram124_checked : box21998_14_gram124.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram116_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram124_run box21998_14_gram124_left_eq box21998_14_gram124_right_eq box21998_14_gram125_checked box21998_14_gram128_checked

def box21998_14_gram116 : Tree 12 := .split 7 0x4391409161909460913090838130 2 8 (126839713103026) box21998_14_gram117 box21998_14_gram124
private theorem box21998_14_gram116_checked : box21998_14_gram116.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram106_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram116_run box21998_14_gram116_left_eq box21998_14_gram116_right_eq box21998_14_gram117_checked box21998_14_gram124_checked

def box21998_14_gram106 : Tree 12 := .split 0 0x0 0 8 (198291177810516) box21998_14_gram107 box21998_14_gram116
private theorem box21998_14_gram106_checked : box21998_14_gram106.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram106_run box21998_14_gram106_left_eq box21998_14_gram106_right_eq box21998_14_gram107_checked box21998_14_gram116_checked

def box21998_14_gram105 : Tree 12 := .split 5 0x91309083918081308410 2 8 (137735418752395) box21998_14_gram106 box21998_14_gram133
private theorem box21998_14_gram105_checked : box21998_14_gram105.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram105_run box21998_14_gram105_left_eq box21998_14_gram105_right_eq box21998_14_gram106_checked box21998_14_gram133_checked

def box21998_14_gram99 : Tree 12 := .split 1 0x7120 0 8 (187252933878527) box21998_14_gram100 box21998_14_gram105
private theorem box21998_14_gram99_checked : box21998_14_gram99.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram99_run box21998_14_gram99_left_eq box21998_14_gram99_right_eq box21998_14_gram100_checked box21998_14_gram105_checked

def box21998_14_gram98 : Tree 12 := .split 0 0x0 2 8 (159526830051132) box21998_14_gram99 box21998_14_gram136
private theorem box21998_14_gram98_checked : box21998_14_gram98.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram96_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram98_run box21998_14_gram98_left_eq box21998_14_gram98_right_eq box21998_14_gram99_checked box21998_14_gram136_checked

def box21998_14_gram96 : Tree 12 := .split 0 0x0 0 8 (165176446014548) box21998_14_gram97 box21998_14_gram98
private theorem box21998_14_gram96_checked : box21998_14_gram96.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram96_run box21998_14_gram96_left_eq box21998_14_gram96_right_eq box21998_14_gram97_checked box21998_14_gram98_checked

def box21998_14_gram2 : Tree 12 := .split 2 0x50213210 2 8 (115944007453658) box21998_14_gram3 box21998_14_gram96
private theorem box21998_14_gram2_checked : box21998_14_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram2_run box21998_14_gram2_left_eq box21998_14_gram2_right_eq box21998_14_gram3_checked box21998_14_gram96_checked

def box21998_14_gram0 : Tree 12 := .split 23 0x2153213032102153213032102153213032102153213032102153213032102153213032102153b093853121303210 0 8 (121023470286590) box21998_14_gram1 box21998_14_gram2
private theorem box21998_14_gram0_checked : box21998_14_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_start = true :=
  Tree.checkToFrom_split_eq box21998_14_gram0_run box21998_14_gram0_left_eq box21998_14_gram0_right_eq box21998_14_gram1_checked box21998_14_gram2_checked

def box21998_14 : CoherenceTree 12 := .box box21998_14_gram0

theorem box21998_14_checked : box21998_14.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21998_14_gram0)
    box21998_14_start_eq box21998_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
