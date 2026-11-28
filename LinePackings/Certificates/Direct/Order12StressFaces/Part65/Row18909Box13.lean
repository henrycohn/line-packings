module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram227
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram240
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram264
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram284
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram302
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram321
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram327
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram339
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram354
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram363
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.box18909_13_gram370

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_13_gram27 : Tree 12 := .split 9 0x937521535391321093752153539193757591 5 9 (-32725048048784) box18909_13_gram28 box18909_13_gram31
private theorem box18909_13_gram27_checked : box18909_13_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram27_run box18909_13_gram27_left_eq box18909_13_gram27_right_eq box18909_13_gram28_checked box18909_13_gram31_checked

def box18909_13_gram26 : Tree 12 := .split 7 0x9175759191759062759191759253 1 9 (63267211360392) box18909_13_gram27 box18909_13_gram54
private theorem box18909_13_gram26_checked : box18909_13_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram26_run box18909_13_gram26_left_eq box18909_13_gram26_right_eq box18909_13_gram27_checked box18909_13_gram54_checked

def box18909_13_gram57 : Tree 12 := .split 1 0x6397 5 9 (35555791553340) box18909_13_gram58 box18909_13_gram75
private theorem box18909_13_gram57_checked : box18909_13_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram57_run box18909_13_gram57_left_eq box18909_13_gram57_right_eq box18909_13_gram58_checked box18909_13_gram75_checked

def box18909_13_gram102 : Tree 12 := .split 0 0x0 5 9 (35555791553340) box18909_13_gram103 box18909_13_gram128
private theorem box18909_13_gram102_checked : box18909_13_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram102_run box18909_13_gram102_left_eq box18909_13_gram102_right_eq box18909_13_gram103_checked box18909_13_gram128_checked

def box18909_13_gram56 : Tree 12 := .split 0 0x0 3 9 (-64713877335184) box18909_13_gram57 box18909_13_gram102
private theorem box18909_13_gram56_checked : box18909_13_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram56_run box18909_13_gram56_left_eq box18909_13_gram56_right_eq box18909_13_gram57_checked box18909_13_gram102_checked

def box18909_13_gram55 : Tree 12 := .split 0 0x0 1 9 (85607668196027) box18909_13_gram56 box18909_13_gram149
private theorem box18909_13_gram55_checked : box18909_13_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram55_run box18909_13_gram55_left_eq box18909_13_gram55_right_eq box18909_13_gram56_checked box18909_13_gram149_checked

def box18909_13_gram25 : Tree 12 := .split 0 0x0 5 9 (1415371752278) box18909_13_gram26 box18909_13_gram55
private theorem box18909_13_gram25_checked : box18909_13_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram25_run box18909_13_gram25_left_eq box18909_13_gram25_right_eq box18909_13_gram26_checked box18909_13_gram55_checked

def box18909_13_gram1 : Tree 12 := .split 14 0x60525021823021303210725321532130321021532130321021533210 3 9 (-101745462568039) box18909_13_gram2 box18909_13_gram25
private theorem box18909_13_gram1_checked : box18909_13_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram1_run box18909_13_gram1_left_eq box18909_13_gram1_right_eq box18909_13_gram2_checked box18909_13_gram25_checked

def box18909_13_gram194 : Tree 12 := .split 1 0x9051 1 9 (56644980149177) box18909_13_gram195 box18909_13_gram210
private theorem box18909_13_gram194_checked : box18909_13_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram193_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram194_run box18909_13_gram194_left_eq box18909_13_gram194_right_eq box18909_13_gram195_checked box18909_13_gram210_checked

def box18909_13_gram223 : Tree 12 := .split 0 0x0 1 9 (56644980149177) box18909_13_gram224 box18909_13_gram227
private theorem box18909_13_gram223_checked : box18909_13_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram193_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram223_run box18909_13_gram223_left_eq box18909_13_gram223_right_eq box18909_13_gram224_checked box18909_13_gram227_checked

def box18909_13_gram193 : Tree 12 := .split 0 0x0 5 9 (101132797984009) box18909_13_gram194 box18909_13_gram223
private theorem box18909_13_gram193_checked : box18909_13_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram192_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram193_run box18909_13_gram193_left_eq box18909_13_gram193_right_eq box18909_13_gram194_checked box18909_13_gram223_checked

def box18909_13_gram192 : Tree 12 := .split 0 0x0 3 9 (-73001715535640) box18909_13_gram193 box18909_13_gram240
private theorem box18909_13_gram192_checked : box18909_13_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram191_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram192_run box18909_13_gram192_left_eq box18909_13_gram192_right_eq box18909_13_gram193_checked box18909_13_gram240_checked

def box18909_13_gram301 : Tree 12 := .split 0 0x0 1 9 (111735222669427) box18909_13_gram302 box18909_13_gram321
private theorem box18909_13_gram301_checked : box18909_13_gram301.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram283_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram301_run box18909_13_gram301_left_eq box18909_13_gram301_right_eq box18909_13_gram302_checked box18909_13_gram321_checked

def box18909_13_gram283 : Tree 12 := .split 0 0x0 5 9 (101132797984009) box18909_13_gram284 box18909_13_gram301
private theorem box18909_13_gram283_checked : box18909_13_gram283.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram263_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram283_run box18909_13_gram283_left_eq box18909_13_gram283_right_eq box18909_13_gram284_checked box18909_13_gram301_checked

def box18909_13_gram263 : Tree 12 := .split 7 0x917474919174749142519174a971 3 9 (-73001715535640) box18909_13_gram264 box18909_13_gram283
private theorem box18909_13_gram263_checked : box18909_13_gram263.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram191_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram263_run box18909_13_gram263_left_eq box18909_13_gram263_right_eq box18909_13_gram264_checked box18909_13_gram283_checked

def box18909_13_gram191 : Tree 12 := .split 0 0x0 1 9 (85607668196027) box18909_13_gram192 box18909_13_gram263
private theorem box18909_13_gram191_checked : box18909_13_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram190_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram191_run box18909_13_gram191_left_eq box18909_13_gram191_right_eq box18909_13_gram192_checked box18909_13_gram263_checked

def box18909_13_gram353 : Tree 12 := .split 2 0x63959051 1 9 (111735222669427) box18909_13_gram354 box18909_13_gram363
private theorem box18909_13_gram353_checked : box18909_13_gram353.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram352_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram353_run box18909_13_gram353_left_eq box18909_13_gram353_right_eq box18909_13_gram354_checked box18909_13_gram363_checked

def box18909_13_gram352 : Tree 12 := .split 1 0x9532 5 9 (161269015072312) box18909_13_gram353 box18909_13_gram370
private theorem box18909_13_gram352_checked : box18909_13_gram352.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram338_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram352_run box18909_13_gram352_left_eq box18909_13_gram352_right_eq box18909_13_gram353_checked box18909_13_gram370_checked

def box18909_13_gram338 : Tree 12 := .split 8 0x9174749191747491917474919174a971 3 9 (-73001715535640) box18909_13_gram339 box18909_13_gram352
private theorem box18909_13_gram338_checked : box18909_13_gram338.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram326_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram338_run box18909_13_gram338_left_eq box18909_13_gram338_right_eq box18909_13_gram339_checked box18909_13_gram352_checked

def box18909_13_gram326 : Tree 12 := .split 0 0x0 1 9 (85607668196027) box18909_13_gram327 box18909_13_gram338
private theorem box18909_13_gram326_checked : box18909_13_gram326.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram190_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram326_run box18909_13_gram326_left_eq box18909_13_gram326_right_eq box18909_13_gram327_checked box18909_13_gram338_checked

def box18909_13_gram190 : Tree 12 := .split 0 0x0 5 9 (132569384613617) box18909_13_gram191 box18909_13_gram326
private theorem box18909_13_gram190_checked : box18909_13_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram162_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram190_run box18909_13_gram190_left_eq box18909_13_gram190_right_eq box18909_13_gram191_checked box18909_13_gram326_checked

def box18909_13_gram162 : Tree 12 := .split 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210 3 9 (-118321138968951) box18909_13_gram163 box18909_13_gram190
private theorem box18909_13_gram162_checked : box18909_13_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram162_run box18909_13_gram162_left_eq box18909_13_gram162_right_eq box18909_13_gram163_checked box18909_13_gram190_checked

def box18909_13_gram0 : Tree 12 := .split 11 0x213032102153213032102153a9719571325121303210 5 9 (69696211354402) box18909_13_gram1 box18909_13_gram162
private theorem box18909_13_gram0_checked : box18909_13_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_start = true :=
  Tree.checkToFrom_split_eq box18909_13_gram0_run box18909_13_gram0_left_eq box18909_13_gram0_right_eq box18909_13_gram1_checked box18909_13_gram162_checked

def box18909_13 : CoherenceTree 12 := .box box18909_13_gram0

theorem box18909_13_checked : box18909_13.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18909_13_gram0)
    box18909_13_start_eq box18909_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
