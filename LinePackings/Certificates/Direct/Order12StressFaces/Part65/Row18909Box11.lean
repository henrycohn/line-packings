module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram264
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram313
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram328
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram335
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.box18909_11_gram342

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_11_gram49 : Tree 12 := .split 1 0x6397 5 9 (31575348841848) box18909_11_gram50 box18909_11_gram67
private theorem box18909_11_gram49_checked : box18909_11_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram49_run box18909_11_gram49_left_eq box18909_11_gram49_right_eq box18909_11_gram50_checked box18909_11_gram67_checked

def box18909_11_gram48 : Tree 12 := .split 1 0x9051 3 9 (-63325006788840) box18909_11_gram49 box18909_11_gram90
private theorem box18909_11_gram48_checked : box18909_11_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram48_run box18909_11_gram48_left_eq box18909_11_gram48_right_eq box18909_11_gram49_checked box18909_11_gram90_checked

def box18909_11_gram47 : Tree 12 := .split 0 0x0 1 9 (84530997227913) box18909_11_gram48 box18909_11_gram135
private theorem box18909_11_gram47_checked : box18909_11_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram47_run box18909_11_gram47_left_eq box18909_11_gram47_right_eq box18909_11_gram48_checked box18909_11_gram135_checked

def box18909_11_gram21 : Tree 12 := .split 0 0x0 5 9 (-3697444856810) box18909_11_gram22 box18909_11_gram47
private theorem box18909_11_gram21_checked : box18909_11_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram21_run box18909_11_gram21_left_eq box18909_11_gram21_right_eq box18909_11_gram22_checked box18909_11_gram47_checked

def box18909_11_gram1 : Tree 12 := .split 21 0x605250218230213032102153213032107253215321303210215321303210215321303210215321303210 3 9 (-101154043172582) box18909_11_gram2 box18909_11_gram21
private theorem box18909_11_gram1_checked : box18909_11_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram1_run box18909_11_gram1_left_eq box18909_11_gram1_right_eq box18909_11_gram2_checked box18909_11_gram21_checked

def box18909_11_gram179 : Tree 12 := .split 1 0x6397 5 9 (99410840429724) box18909_11_gram180 box18909_11_gram207
private theorem box18909_11_gram179_checked : box18909_11_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram178_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram179_run box18909_11_gram179_left_eq box18909_11_gram179_right_eq box18909_11_gram180_checked box18909_11_gram207_checked

def box18909_11_gram178 : Tree 12 := .split 0 0x0 3 9 (-71177256309251) box18909_11_gram179 box18909_11_gram224
private theorem box18909_11_gram178_checked : box18909_11_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram177_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram178_run box18909_11_gram178_left_eq box18909_11_gram178_right_eq box18909_11_gram179_checked box18909_11_gram224_checked

def box18909_11_gram263 : Tree 12 := .split 0 0x0 5 9 (99410840429724) box18909_11_gram264 box18909_11_gram281
private theorem box18909_11_gram263_checked : box18909_11_gram263.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram241_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram263_run box18909_11_gram263_left_eq box18909_11_gram263_right_eq box18909_11_gram264_checked box18909_11_gram281_checked

def box18909_11_gram241 : Tree 12 := .split 5 0x9174749142519174a971 3 9 (-71177256309251) box18909_11_gram242 box18909_11_gram263
private theorem box18909_11_gram241_checked : box18909_11_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram177_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram241_run box18909_11_gram241_left_eq box18909_11_gram241_right_eq box18909_11_gram242_checked box18909_11_gram263_checked

def box18909_11_gram177 : Tree 12 := .split 0 0x0 1 9 (84530997227913) box18909_11_gram178 box18909_11_gram241
private theorem box18909_11_gram177_checked : box18909_11_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram176_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram177_run box18909_11_gram177_left_eq box18909_11_gram177_right_eq box18909_11_gram178_checked box18909_11_gram241_checked

def box18909_11_gram327 : Tree 12 := .split 1 0x9051 1 9 (111461825215968) box18909_11_gram328 box18909_11_gram335
private theorem box18909_11_gram327_checked : box18909_11_gram327.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram326_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram327_run box18909_11_gram327_left_eq box18909_11_gram327_right_eq box18909_11_gram328_checked box18909_11_gram335_checked

def box18909_11_gram326 : Tree 12 := .split 1 0x9532 5 9 (161801635775740) box18909_11_gram327 box18909_11_gram342
private theorem box18909_11_gram326_checked : box18909_11_gram326.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram312_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram326_run box18909_11_gram326_left_eq box18909_11_gram326_right_eq box18909_11_gram327_checked box18909_11_gram342_checked

def box18909_11_gram312 : Tree 12 := .split 6 0x91747491917474919174a971 3 9 (-71177256309251) box18909_11_gram313 box18909_11_gram326
private theorem box18909_11_gram312_checked : box18909_11_gram312.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram302_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram312_run box18909_11_gram312_left_eq box18909_11_gram312_right_eq box18909_11_gram313_checked box18909_11_gram326_checked

def box18909_11_gram302 : Tree 12 := .split 0 0x0 1 9 (84530997227913) box18909_11_gram303 box18909_11_gram312
private theorem box18909_11_gram302_checked : box18909_11_gram302.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram176_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram302_run box18909_11_gram302_left_eq box18909_11_gram302_right_eq box18909_11_gram303_checked box18909_11_gram312_checked

def box18909_11_gram176 : Tree 12 := .split 0 0x0 5 9 (131973538318943) box18909_11_gram177 box18909_11_gram302
private theorem box18909_11_gram176_checked : box18909_11_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram148_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram176_run box18909_11_gram176_left_eq box18909_11_gram176_right_eq box18909_11_gram177_checked box18909_11_gram302_checked

def box18909_11_gram148 : Tree 12 := .split 15 0x605250218230213032102153213032102153213032102153213032102153 3 9 (-116858542213403) box18909_11_gram149 box18909_11_gram176
private theorem box18909_11_gram148_checked : box18909_11_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram148_run box18909_11_gram148_left_eq box18909_11_gram148_right_eq box18909_11_gram149_checked box18909_11_gram176_checked

def box18909_11_gram0 : Tree 12 := .split 18 0x213032102153213032102153213032102153213032102153a97195714380814021303210 5 9 (66848142540506) box18909_11_gram1 box18909_11_gram148
private theorem box18909_11_gram0_checked : box18909_11_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_start = true :=
  Tree.checkToFrom_split_eq box18909_11_gram0_run box18909_11_gram0_left_eq box18909_11_gram0_right_eq box18909_11_gram1_checked box18909_11_gram148_checked

def box18909_11 : CoherenceTree 12 := .box box18909_11_gram0

theorem box18909_11_checked : box18909_11.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18909_11_gram0)
    box18909_11_start_eq box18909_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
