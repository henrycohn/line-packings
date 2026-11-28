module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram228
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram248
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram268
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram286
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram301
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram309
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram321
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram336
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram343
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.box18909_12_gram350

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_12_gram49 : Tree 12 := .split 1 0x6397 5 9 (33544808337840) box18909_12_gram50 box18909_12_gram67
private theorem box18909_12_gram49_checked : box18909_12_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram49_run box18909_12_gram49_left_eq box18909_12_gram49_right_eq box18909_12_gram50_checked box18909_12_gram67_checked

def box18909_12_gram92 : Tree 12 := .split 0 0x0 5 9 (33544808337840) box18909_12_gram93 box18909_12_gram116
private theorem box18909_12_gram92_checked : box18909_12_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram92_run box18909_12_gram92_left_eq box18909_12_gram92_right_eq box18909_12_gram93_checked box18909_12_gram116_checked

def box18909_12_gram48 : Tree 12 := .split 0 0x0 3 9 (-64015990476452) box18909_12_gram49 box18909_12_gram92
private theorem box18909_12_gram48_checked : box18909_12_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram48_run box18909_12_gram48_left_eq box18909_12_gram48_right_eq box18909_12_gram49_checked box18909_12_gram92_checked

def box18909_12_gram47 : Tree 12 := .split 0 0x0 1 9 (85071635195879) box18909_12_gram48 box18909_12_gram137
private theorem box18909_12_gram47_checked : box18909_12_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram47_run box18909_12_gram47_left_eq box18909_12_gram47_right_eq box18909_12_gram48_checked box18909_12_gram137_checked

def box18909_12_gram23 : Tree 12 := .split 0 0x0 5 9 (-1165444926183) box18909_12_gram24 box18909_12_gram47
private theorem box18909_12_gram23_checked : box18909_12_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram23_run box18909_12_gram23_left_eq box18909_12_gram23_right_eq box18909_12_gram24_checked box18909_12_gram47_checked

def box18909_12_gram1 : Tree 12 := .split 5 0x72536052935150218230 3 9 (-101443819468446) box18909_12_gram2 box18909_12_gram23
private theorem box18909_12_gram1_checked : box18909_12_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram1_run box18909_12_gram1_left_eq box18909_12_gram1_right_eq box18909_12_gram2_checked box18909_12_gram23_checked

def box18909_12_gram183 : Tree 12 := .split 0 0x0 5 9 (100258742898591) box18909_12_gram184 box18909_12_gram211
private theorem box18909_12_gram183_checked : box18909_12_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram182_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram183_run box18909_12_gram183_left_eq box18909_12_gram183_right_eq box18909_12_gram184_checked box18909_12_gram211_checked

def box18909_12_gram182 : Tree 12 := .split 0 0x0 3 9 (-72088758595504) box18909_12_gram183 box18909_12_gram228
private theorem box18909_12_gram182_checked : box18909_12_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram181_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram182_run box18909_12_gram182_left_eq box18909_12_gram182_right_eq box18909_12_gram183_checked box18909_12_gram228_checked

def box18909_12_gram285 : Tree 12 := .split 0 0x0 1 9 (111603389561265) box18909_12_gram286 box18909_12_gram301
private theorem box18909_12_gram285_checked : box18909_12_gram285.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram267_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram285_run box18909_12_gram285_left_eq box18909_12_gram285_right_eq box18909_12_gram286_checked box18909_12_gram301_checked

def box18909_12_gram267 : Tree 12 := .split 0 0x0 5 9 (100258742898591) box18909_12_gram268 box18909_12_gram285
private theorem box18909_12_gram267_checked : box18909_12_gram267.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram247_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram267_run box18909_12_gram267_left_eq box18909_12_gram267_right_eq box18909_12_gram268_checked box18909_12_gram285_checked

def box18909_12_gram247 : Tree 12 := .split 4 0x917474919174a971 3 9 (-72088758595504) box18909_12_gram248 box18909_12_gram267
private theorem box18909_12_gram247_checked : box18909_12_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram181_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram247_run box18909_12_gram247_left_eq box18909_12_gram247_right_eq box18909_12_gram248_checked box18909_12_gram267_checked

def box18909_12_gram181 : Tree 12 := .split 0 0x0 1 9 (85071635195879) box18909_12_gram182 box18909_12_gram247
private theorem box18909_12_gram181_checked : box18909_12_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram180_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram181_run box18909_12_gram181_left_eq box18909_12_gram181_right_eq box18909_12_gram182_checked box18909_12_gram247_checked

def box18909_12_gram335 : Tree 12 := .split 2 0x63959051 1 9 (111603389561265) box18909_12_gram336 box18909_12_gram343
private theorem box18909_12_gram335_checked : box18909_12_gram335.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram334_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram335_run box18909_12_gram335_left_eq box18909_12_gram335_right_eq box18909_12_gram336_checked box18909_12_gram343_checked

def box18909_12_gram334 : Tree 12 := .split 3 0x659292539532 5 9 (161530842616594) box18909_12_gram335 box18909_12_gram350
private theorem box18909_12_gram334_checked : box18909_12_gram334.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram320_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram334_run box18909_12_gram334_left_eq box18909_12_gram334_right_eq box18909_12_gram335_checked box18909_12_gram350_checked

def box18909_12_gram320 : Tree 12 := .split 6 0x91747491917474919174a971 3 9 (-72088758595504) box18909_12_gram321 box18909_12_gram334
private theorem box18909_12_gram320_checked : box18909_12_gram320.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram308_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram320_run box18909_12_gram320_left_eq box18909_12_gram320_right_eq box18909_12_gram321_checked box18909_12_gram334_checked

def box18909_12_gram308 : Tree 12 := .split 0 0x0 1 9 (85071635195879) box18909_12_gram309 box18909_12_gram320
private theorem box18909_12_gram308_checked : box18909_12_gram308.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram180_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram308_run box18909_12_gram308_left_eq box18909_12_gram308_right_eq box18909_12_gram309_checked box18909_12_gram320_checked

def box18909_12_gram180 : Tree 12 := .split 0 0x0 5 9 (132262424195319) box18909_12_gram181 box18909_12_gram308
private theorem box18909_12_gram180_checked : box18909_12_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram150_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram180_run box18909_12_gram180_left_eq box18909_12_gram180_right_eq box18909_12_gram181_checked box18909_12_gram308_checked

def box18909_12_gram150 : Tree 12 := .split 20 0x42103210215360525021823021303210215321303210215321303210215321303210215321303210 3 9 (-117589355706549) box18909_12_gram151 box18909_12_gram180
private theorem box18909_12_gram150_checked : box18909_12_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram150_run box18909_12_gram150_left_eq box18909_12_gram150_right_eq box18909_12_gram151_checked box18909_12_gram180_checked

def box18909_12_gram0 : Tree 12 := .split 24 0x21532130321021532130321021532130321021532130321021532130321021532130321021539571a471438021303210 5 9 (68255061601863) box18909_12_gram1 box18909_12_gram150
private theorem box18909_12_gram0_checked : box18909_12_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_start = true :=
  Tree.checkToFrom_split_eq box18909_12_gram0_run box18909_12_gram0_left_eq box18909_12_gram0_right_eq box18909_12_gram1_checked box18909_12_gram150_checked

def box18909_12 : CoherenceTree 12 := .box box18909_12_gram0

theorem box18909_12_checked : box18909_12.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18909_12_gram0)
    box18909_12_start_eq box18909_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
