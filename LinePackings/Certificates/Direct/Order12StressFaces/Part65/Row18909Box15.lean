module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram226
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram248
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram268
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram292
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram314
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram330
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram349
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram355
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram365
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram389
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.box18909_15_gram396

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_15_gram3 : Tree 12 := .split 0 0x0 5 9 (32233552038280) box18909_15_gram4 box18909_15_gram11
private theorem box18909_15_gram3_checked : box18909_15_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram3_run box18909_15_gram3_left_eq box18909_15_gram3_right_eq box18909_15_gram4_checked box18909_15_gram11_checked

def box18909_15_gram2 : Tree 12 := .split 2 0x63979531 1 9 (74550738097320) box18909_15_gram3 box18909_15_gram28
private theorem box18909_15_gram2_checked : box18909_15_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram2_run box18909_15_gram2_left_eq box18909_15_gram2_right_eq box18909_15_gram3_checked box18909_15_gram28_checked

def box18909_15_gram37 : Tree 12 := .split 5 0x21303210215321303210 3 9 (-69936598916835) box18909_15_gram38 box18909_15_gram47
private theorem box18909_15_gram37_checked : box18909_15_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram37_run box18909_15_gram37_left_eq box18909_15_gram37_right_eq box18909_15_gram38_checked box18909_15_gram47_checked

def box18909_15_gram31 : Tree 12 := .split 8 0x93752153539121303210937521535391 5 9 (-26251239951336) box18909_15_gram32 box18909_15_gram37
private theorem box18909_15_gram31_checked : box18909_15_gram31.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram31_run box18909_15_gram31_left_eq box18909_15_gram31_right_eq box18909_15_gram32_checked box18909_15_gram37_checked

def box18909_15_gram30 : Tree 12 := .split 6 0x905191757591917575919175 1 9 (63616642937699) box18909_15_gram31 box18909_15_gram64
private theorem box18909_15_gram30_checked : box18909_15_gram30.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram30_run box18909_15_gram30_left_eq box18909_15_gram30_right_eq box18909_15_gram31_checked box18909_15_gram64_checked

def box18909_15_gram67 : Tree 12 := .split 1 0x6397 5 9 (39706025656170) box18909_15_gram68 box18909_15_gram95
private theorem box18909_15_gram67_checked : box18909_15_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram67_run box18909_15_gram67_left_eq box18909_15_gram67_right_eq box18909_15_gram68_checked box18909_15_gram95_checked

def box18909_15_gram122 : Tree 12 := .split 0 0x0 5 9 (39706025656170) box18909_15_gram123 box18909_15_gram148
private theorem box18909_15_gram122_checked : box18909_15_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram122_run box18909_15_gram122_left_eq box18909_15_gram122_right_eq box18909_15_gram123_checked box18909_15_gram148_checked

def box18909_15_gram66 : Tree 12 := .split 0 0x0 3 9 (-66131211870909) box18909_15_gram67 box18909_15_gram122
private theorem box18909_15_gram66_checked : box18909_15_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram66_run box18909_15_gram66_left_eq box18909_15_gram66_right_eq box18909_15_gram67_checked box18909_15_gram122_checked

def box18909_15_gram65 : Tree 12 := .split 0 0x0 1 9 (86665236562250) box18909_15_gram66 box18909_15_gram169
private theorem box18909_15_gram65_checked : box18909_15_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram65_run box18909_15_gram65_left_eq box18909_15_gram65_right_eq box18909_15_gram66_checked box18909_15_gram169_checked

def box18909_15_gram29 : Tree 12 := .split 0 0x0 5 9 (6727392852417) box18909_15_gram30 box18909_15_gram65
private theorem box18909_15_gram29_checked : box18909_15_gram29.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram29_run box18909_15_gram29_left_eq box18909_15_gram29_right_eq box18909_15_gram30_checked box18909_15_gram65_checked

def box18909_15_gram1 : Tree 12 := .split 19 0x3210725321536052502182302130321021532130321021532130321021533210215321303210 3 9 (-102386051788216) box18909_15_gram2 box18909_15_gram29
private theorem box18909_15_gram1_checked : box18909_15_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram1_run box18909_15_gram1_left_eq box18909_15_gram1_right_eq box18909_15_gram2_checked box18909_15_gram29_checked

def box18909_15_gram211 : Tree 12 := .split 2 0x43919031 3 9 (-97309804089542) box18909_15_gram212 box18909_15_gram219
private theorem box18909_15_gram211_checked : box18909_15_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram210_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram211_run box18909_15_gram211_left_eq box18909_15_gram211_right_eq box18909_15_gram212_checked box18909_15_gram219_checked

def box18909_15_gram210 : Tree 12 := .split 1 0x9051 1 9 (58270804257926) box18909_15_gram211 box18909_15_gram226
private theorem box18909_15_gram210_checked : box18909_15_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram209_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram210_run box18909_15_gram210_left_eq box18909_15_gram210_right_eq box18909_15_gram211_checked box18909_15_gram226_checked

def box18909_15_gram247 : Tree 12 := .split 2 0x74919051 3 9 (-97309804089542) box18909_15_gram248 box18909_15_gram255
private theorem box18909_15_gram247_checked : box18909_15_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram241_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram247_run box18909_15_gram247_left_eq box18909_15_gram247_right_eq box18909_15_gram248_checked box18909_15_gram255_checked

def box18909_15_gram241 : Tree 12 := .split 0 0x0 1 9 (58270804257926) box18909_15_gram242 box18909_15_gram247
private theorem box18909_15_gram241_checked : box18909_15_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram209_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram241_run box18909_15_gram241_left_eq box18909_15_gram241_right_eq box18909_15_gram242_checked box18909_15_gram247_checked

def box18909_15_gram209 : Tree 12 := .split 0 0x0 5 9 (102962482818825) box18909_15_gram210 box18909_15_gram241
private theorem box18909_15_gram209_checked : box18909_15_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram208_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram209_run box18909_15_gram209_left_eq box18909_15_gram209_right_eq box18909_15_gram210_checked box18909_15_gram241_checked

def box18909_15_gram208 : Tree 12 := .split 0 0x0 3 9 (-74831993377562) box18909_15_gram209 box18909_15_gram268
private theorem box18909_15_gram208_checked : box18909_15_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram207_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram208_run box18909_15_gram208_left_eq box18909_15_gram208_right_eq box18909_15_gram209_checked box18909_15_gram268_checked

def box18909_15_gram329 : Tree 12 := .split 0 0x0 1 9 (111968264630948) box18909_15_gram330 box18909_15_gram349
private theorem box18909_15_gram329_checked : box18909_15_gram329.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram313_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram329_run box18909_15_gram329_left_eq box18909_15_gram329_right_eq box18909_15_gram330_checked box18909_15_gram349_checked

def box18909_15_gram313 : Tree 12 := .split 0 0x0 5 9 (102962482818825) box18909_15_gram314 box18909_15_gram329
private theorem box18909_15_gram313_checked : box18909_15_gram313.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram291_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram313_run box18909_15_gram313_left_eq box18909_15_gram313_right_eq box18909_15_gram314_checked box18909_15_gram329_checked

def box18909_15_gram291 : Tree 12 := .split 9 0x91747491917474919174749142519174a971 3 9 (-74831993377562) box18909_15_gram292 box18909_15_gram313
private theorem box18909_15_gram291_checked : box18909_15_gram291.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram207_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram291_run box18909_15_gram291_left_eq box18909_15_gram291_right_eq box18909_15_gram292_checked box18909_15_gram313_checked

def box18909_15_gram207 : Tree 12 := .split 0 0x0 1 9 (86665236562250) box18909_15_gram208 box18909_15_gram291
private theorem box18909_15_gram207_checked : box18909_15_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram206_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram207_run box18909_15_gram207_left_eq box18909_15_gram207_right_eq box18909_15_gram208_checked box18909_15_gram291_checked

def box18909_15_gram379 : Tree 12 := .split 2 0x63959051 1 9 (111968264630948) box18909_15_gram380 box18909_15_gram389
private theorem box18909_15_gram379_checked : box18909_15_gram379.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram378_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram379_run box18909_15_gram379_left_eq box18909_15_gram379_right_eq box18909_15_gram380_checked box18909_15_gram389_checked

def box18909_15_gram378 : Tree 12 := .split 4 0x6152659292539532 5 9 (160774677143437) box18909_15_gram379 box18909_15_gram396
private theorem box18909_15_gram378_checked : box18909_15_gram378.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram364_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram378_run box18909_15_gram378_left_eq box18909_15_gram378_right_eq box18909_15_gram379_checked box18909_15_gram396_checked

def box18909_15_gram364 : Tree 12 := .split 6 0x91747491917474919174a971 3 9 (-74831993377562) box18909_15_gram365 box18909_15_gram378
private theorem box18909_15_gram364_checked : box18909_15_gram364.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram354_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram364_run box18909_15_gram364_left_eq box18909_15_gram364_right_eq box18909_15_gram365_checked box18909_15_gram378_checked

def box18909_15_gram354 : Tree 12 := .split 0 0x0 1 9 (86665236562250) box18909_15_gram355 box18909_15_gram364
private theorem box18909_15_gram354_checked : box18909_15_gram354.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram206_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram354_run box18909_15_gram354_left_eq box18909_15_gram354_right_eq box18909_15_gram355_checked box18909_15_gram364_checked

def box18909_15_gram206 : Tree 12 := .split 0 0x0 5 9 (133240307177726) box18909_15_gram207 box18909_15_gram354
private theorem box18909_15_gram206_checked : box18909_15_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram180_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram206_run box18909_15_gram206_left_eq box18909_15_gram206_right_eq box18909_15_gram207_checked box18909_15_gram354_checked

def box18909_15_gram180 : Tree 12 := .split 24 0x502182302130321021532130321021536052502121303210215321303210215321303210215321303210215321303210 3 9 (-119787614801521) box18909_15_gram181 box18909_15_gram206
private theorem box18909_15_gram180_checked : box18909_15_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram180_run box18909_15_gram180_left_eq box18909_15_gram180_right_eq box18909_15_gram181_checked box18909_15_gram206_checked

def box18909_15_gram0 : Tree 12 := .split 9 0x2130215332102153a9719571a47121303210 5 9 (72684658459924) box18909_15_gram1 box18909_15_gram180
private theorem box18909_15_gram0_checked : box18909_15_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_start = true :=
  Tree.checkToFrom_split_eq box18909_15_gram0_run box18909_15_gram0_left_eq box18909_15_gram0_right_eq box18909_15_gram1_checked box18909_15_gram180_checked

def box18909_15 : CoherenceTree 12 := .box box18909_15_gram0

theorem box18909_15_checked : box18909_15.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18909_15_gram0)
    box18909_15_start_eq box18909_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
