module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram174
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.box21998_15_gram182

/-! # Gram checks for row 21998 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_15_gram4 : Tree 12 := .split 1 0x9083 2 8 (73003221241005) box21998_15_gram5 box21998_15_gram16
private theorem box21998_15_gram4_checked : box21998_15_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram4_run box21998_15_gram4_left_eq box21998_15_gram4_right_eq box21998_15_gram5_checked box21998_15_gram16_checked

def box21998_15_gram25 : Tree 12 := .split 7 0xb093978391839083738291808130 2 8 (56046497182172) box21998_15_gram26 box21998_15_gram31
private theorem box21998_15_gram25_checked : box21998_15_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram25_run box21998_15_gram25_left_eq box21998_15_gram25_right_eq box21998_15_gram26_checked box21998_15_gram31_checked

def box21998_15_gram24 : Tree 12 := .split 0 0x0 0 8 (186059043502563) box21998_15_gram25 box21998_15_gram42
private theorem box21998_15_gram24_checked : box21998_15_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram24_run box21998_15_gram24_left_eq box21998_15_gram24_right_eq box21998_15_gram25_checked box21998_15_gram42_checked

def box21998_15_gram48 : Tree 12 := .split 4 0xb093908391808410 2 8 (96102212746330) box21998_15_gram49 box21998_15_gram58
private theorem box21998_15_gram48_checked : box21998_15_gram48.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram48_run box21998_15_gram48_left_eq box21998_15_gram48_right_eq box21998_15_gram49_checked box21998_15_gram58_checked

def box21998_15_gram84 : Tree 12 := .split 8 0x76919781719061909130908382308410 2 8 (90702170482502) box21998_15_gram85 box21998_15_gram88
private theorem box21998_15_gram84_checked : box21998_15_gram84.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram84_run box21998_15_gram84_left_eq box21998_15_gram84_right_eq box21998_15_gram85_checked box21998_15_gram88_checked

def box21998_15_gram70 : Tree 12 := .split 5 0x71909783738270823280 0 8 (198702296769904) box21998_15_gram71 box21998_15_gram84
private theorem box21998_15_gram70_checked : box21998_15_gram70.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram70_run box21998_15_gram70_left_eq box21998_15_gram70_right_eq box21998_15_gram71_checked box21998_15_gram84_checked

def box21998_15_gram106 : Tree 12 := .split 2 0xb2533280 0 8 (204200577209671) box21998_15_gram107 box21998_15_gram112
private theorem box21998_15_gram106_checked : box21998_15_gram106.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram106_run box21998_15_gram106_left_eq box21998_15_gram106_right_eq box21998_15_gram107_checked box21998_15_gram112_checked

def box21998_15_gram105 : Tree 12 := .split 12 0x769197817190978171906190913090837182708281308410 2 8 (106116141637369) box21998_15_gram106 box21998_15_gram119
private theorem box21998_15_gram105_checked : box21998_15_gram105.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram105_run box21998_15_gram105_left_eq box21998_15_gram105_right_eq box21998_15_gram106_checked box21998_15_gram119_checked

def box21998_15_gram93 : Tree 12 := .split 0 0x0 0 8 (198702296769904) box21998_15_gram94 box21998_15_gram105
private theorem box21998_15_gram93_checked : box21998_15_gram93.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram93_run box21998_15_gram93_left_eq box21998_15_gram93_right_eq box21998_15_gram94_checked box21998_15_gram105_checked

def box21998_15_gram69 : Tree 12 := .split 1 0x9180 2 8 (96102212746330) box21998_15_gram70 box21998_15_gram93
private theorem box21998_15_gram69_checked : box21998_15_gram69.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram69_run box21998_15_gram69_left_eq box21998_15_gram69_right_eq box21998_15_gram70_checked box21998_15_gram93_checked

def box21998_15_gram47 : Tree 12 := .split 0 0x0 0 8 (187705735890370) box21998_15_gram48 box21998_15_gram69
private theorem box21998_15_gram47_checked : box21998_15_gram47.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram47_run box21998_15_gram47_left_eq box21998_15_gram47_right_eq box21998_15_gram48_checked box21998_15_gram69_checked

def box21998_15_gram23 : Tree 12 := .split 2 0x71208230 2 8 (76074354964251) box21998_15_gram24 box21998_15_gram47
private theorem box21998_15_gram23_checked : box21998_15_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram23_run box21998_15_gram23_left_eq box21998_15_gram23_right_eq box21998_15_gram24_checked box21998_15_gram47_checked

def box21998_15_gram3 : Tree 12 := .split 0 0x0 0 8 (165712614131302) box21998_15_gram4 box21998_15_gram23
private theorem box21998_15_gram3_checked : box21998_15_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram3_run box21998_15_gram3_left_eq box21998_15_gram3_right_eq box21998_15_gram4_checked box21998_15_gram23_checked

def box21998_15_gram149 : Tree 12 := .split 6 0x719097817190718570828532 0 8 (204200577209671) box21998_15_gram150 box21998_15_gram157
private theorem box21998_15_gram149_checked : box21998_15_gram149.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram149_run box21998_15_gram149_left_eq box21998_15_gram149_right_eq box21998_15_gram150_checked box21998_15_gram157_checked

def box21998_15_gram168 : Tree 12 := .split 61 0xa197a097a9b2a287b051a841b198a197a9b28491b85194609510b198a287b25340915381b851a8418521502121909460b198a1974091928194604091978171902190946071857532869176918491409197819281b851a9417190619097809460b1987185218591839083b4927382708284313280218081308410 2 8 (132302639011184) box21998_15_gram169 box21998_15_gram174
private theorem box21998_15_gram168_checked : box21998_15_gram168.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram162_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram168_run box21998_15_gram168_left_eq box21998_15_gram168_right_eq box21998_15_gram169_checked box21998_15_gram174_checked

def box21998_15_gram162 : Tree 12 := .split 12 0xa9419460b832b25353212190718521859281852132802180 0 8 (204200577209671) box21998_15_gram163 box21998_15_gram168
private theorem box21998_15_gram162_checked : box21998_15_gram162.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram162_run box21998_15_gram162_left_eq box21998_15_gram162_right_eq box21998_15_gram163_checked box21998_15_gram168_checked

def box21998_15_gram148 : Tree 12 := .split 7 0x4391619091309083215332808130 2 8 (126911782850259) box21998_15_gram149 box21998_15_gram162
private theorem box21998_15_gram148_checked : box21998_15_gram148.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram148_run box21998_15_gram148_left_eq box21998_15_gram148_right_eq box21998_15_gram149_checked box21998_15_gram162_checked

def box21998_15_gram136 : Tree 12 := .split 0 0x0 0 8 (198702296769904) box21998_15_gram137 box21998_15_gram148
private theorem box21998_15_gram136_checked : box21998_15_gram136.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram136_run box21998_15_gram136_left_eq box21998_15_gram136_right_eq box21998_15_gram137_checked box21998_15_gram148_checked

def box21998_15_gram135 : Tree 12 := .split 5 0x91309083918081308410 2 8 (137693495172110) box21998_15_gram136 box21998_15_gram177
private theorem box21998_15_gram135_checked : box21998_15_gram135.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram129_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram135_run box21998_15_gram135_left_eq box21998_15_gram135_right_eq box21998_15_gram136_checked box21998_15_gram177_checked

def box21998_15_gram129 : Tree 12 := .split 1 0x7120 0 8 (187705735890370) box21998_15_gram130 box21998_15_gram135
private theorem box21998_15_gram129_checked : box21998_15_gram129.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram129_run box21998_15_gram129_left_eq box21998_15_gram129_right_eq box21998_15_gram130_checked box21998_15_gram135_checked

def box21998_15_gram128 : Tree 12 := .split 0 0x0 2 8 (159256919815812) box21998_15_gram129 box21998_15_gram182
private theorem box21998_15_gram128_checked : box21998_15_gram128.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram126_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram128_run box21998_15_gram128_left_eq box21998_15_gram128_right_eq box21998_15_gram129_checked box21998_15_gram182_checked

def box21998_15_gram126 : Tree 12 := .split 0 0x0 0 8 (165712614131302) box21998_15_gram127 box21998_15_gram128
private theorem box21998_15_gram126_checked : box21998_15_gram126.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram126_run box21998_15_gram126_left_eq box21998_15_gram126_right_eq box21998_15_gram127_checked box21998_15_gram128_checked

def box21998_15_gram2 : Tree 12 := .split 1 0x5021 2 8 (116130070528409) box21998_15_gram3 box21998_15_gram126
private theorem box21998_15_gram2_checked : box21998_15_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram2_run box21998_15_gram2_left_eq box21998_15_gram2_right_eq box21998_15_gram3_checked box21998_15_gram126_checked

def box21998_15_gram0 : Tree 12 := .split 21 0x215321303210215321303210215321303210215321303210215321303210215321303210853121303210 0 8 (121726370613165) box21998_15_gram1 box21998_15_gram2
private theorem box21998_15_gram0_checked : box21998_15_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_start = true :=
  Tree.checkToFrom_split_eq box21998_15_gram0_run box21998_15_gram0_left_eq box21998_15_gram0_right_eq box21998_15_gram1_checked box21998_15_gram2_checked

def box21998_15 : CoherenceTree 12 := .box box21998_15_gram0

theorem box21998_15_checked : box21998_15.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21998_15_gram0)
    box21998_15_start_eq box21998_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
