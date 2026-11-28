module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram227
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.box18909_5_gram240

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_5_gram40 : Tree 12 := .split 0 0x0 3 9 (-58422050630361) box18909_5_gram41 box18909_5_gram66
private theorem box18909_5_gram40_checked : box18909_5_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram40_run box18909_5_gram40_left_eq box18909_5_gram40_right_eq box18909_5_gram41_checked box18909_5_gram66_checked

def box18909_5_gram20 : Tree 12 := .split 1 0x9051 5 9 (-4596773658662) box18909_5_gram21 box18909_5_gram40
private theorem box18909_5_gram20_checked : box18909_5_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram20_run box18909_5_gram20_left_eq box18909_5_gram20_right_eq box18909_5_gram21_checked box18909_5_gram40_checked

def box18909_5_gram19 : Tree 12 := .split 0 0x0 1 9 (81199466508650) box18909_5_gram20 box18909_5_gram83
private theorem box18909_5_gram19_checked : box18909_5_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram19_run box18909_5_gram19_left_eq box18909_5_gram19_right_eq box18909_5_gram20_checked box18909_5_gram83_checked

def box18909_5_gram1 : Tree 12 := .split 16 0x6052502182302130321021532130321072532153213032102153935121303210 3 9 (-97860547023036) box18909_5_gram2 box18909_5_gram19
private theorem box18909_5_gram1_checked : box18909_5_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram1_run box18909_5_gram1_left_eq box18909_5_gram1_right_eq box18909_5_gram2_checked box18909_5_gram19_checked

def box18909_5_gram128 : Tree 12 := .split 1 0x6194 3 9 (-65738790323292) box18909_5_gram129 box18909_5_gram156
private theorem box18909_5_gram128_checked : box18909_5_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram127_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram128_run box18909_5_gram128_left_eq box18909_5_gram128_right_eq box18909_5_gram129_checked box18909_5_gram156_checked

def box18909_5_gram165 : Tree 12 := .split 5 0x9174749142519174a971 3 9 (-65738790323292) box18909_5_gram166 box18909_5_gram185
private theorem box18909_5_gram165_checked : box18909_5_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram127_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram165_run box18909_5_gram165_left_eq box18909_5_gram165_right_eq box18909_5_gram166_checked box18909_5_gram185_checked

def box18909_5_gram127 : Tree 12 := .split 0 0x0 1 9 (81199466508650) box18909_5_gram128 box18909_5_gram165
private theorem box18909_5_gram127_checked : box18909_5_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram126_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram127_run box18909_5_gram127_left_eq box18909_5_gram127_right_eq box18909_5_gram128_checked box18909_5_gram165_checked

def box18909_5_gram226 : Tree 12 := .split 1 0x9174 3 9 (-65738790323292) box18909_5_gram227 box18909_5_gram240
private theorem box18909_5_gram226_checked : box18909_5_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram220_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram226_run box18909_5_gram226_left_eq box18909_5_gram226_right_eq box18909_5_gram227_checked box18909_5_gram240_checked

def box18909_5_gram220 : Tree 12 := .split 1 0x6593 1 9 (81199466508650) box18909_5_gram221 box18909_5_gram226
private theorem box18909_5_gram220_checked : box18909_5_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram126_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram220_run box18909_5_gram220_left_eq box18909_5_gram220_right_eq box18909_5_gram221_checked box18909_5_gram226_checked

def box18909_5_gram126 : Tree 12 := .split 0 0x0 5 9 (128817432209322) box18909_5_gram127 box18909_5_gram220
private theorem box18909_5_gram126_checked : box18909_5_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram94_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram126_run box18909_5_gram126_left_eq box18909_5_gram126_right_eq box18909_5_gram127_checked box18909_5_gram220_checked

def box18909_5_gram94 : Tree 12 := .split 17 0x60525021823021303210215321303210215321303210215321303210215321303210 3 9 (-112494026408898) box18909_5_gram95 box18909_5_gram126
private theorem box18909_5_gram94_checked : box18909_5_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram94_run box18909_5_gram94_left_eq box18909_5_gram94_right_eq box18909_5_gram95_checked box18909_5_gram126_checked

def box18909_5_gram0 : Tree 12 := .split 15 0x215321303210215321303210215321303210a17521533251953143802130 5 9 (55545836594040) box18909_5_gram1 box18909_5_gram94
private theorem box18909_5_gram0_checked : box18909_5_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_start = true :=
  Tree.checkToFrom_split_eq box18909_5_gram0_run box18909_5_gram0_left_eq box18909_5_gram0_right_eq box18909_5_gram1_checked box18909_5_gram94_checked

def box18909_5 : CoherenceTree 12 := .box box18909_5_gram0

theorem box18909_5_checked : box18909_5.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box18909_5_gram0)
    box18909_5_start_eq box18909_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
