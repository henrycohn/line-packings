module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram175
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram186
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram196
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram259
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram271
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.box18909_8_gram290

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_8_gram21 : Tree 12 := .split 5 0x72539375539193756194 3 9 (-64150463823959) box18909_8_gram22 box18909_8_gram27
private theorem box18909_8_gram21_checked : box18909_8_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram21_run box18909_8_gram21_left_eq box18909_8_gram21_right_eq box18909_8_gram22_checked box18909_8_gram27_checked

def box18909_8_gram20 : Tree 12 := .split 2 0x90629253 1 9 (66114669779695) box18909_8_gram21 box18909_8_gram44
private theorem box18909_8_gram20_checked : box18909_8_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram20_run box18909_8_gram20_left_eq box18909_8_gram20_right_eq box18909_8_gram21_checked box18909_8_gram44_checked

def box18909_8_gram47 : Tree 12 := .split 1 0x6397 5 9 (28454588107406) box18909_8_gram48 box18909_8_gram65
private theorem box18909_8_gram47_checked : box18909_8_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram47_run box18909_8_gram47_left_eq box18909_8_gram47_right_eq box18909_8_gram48_checked box18909_8_gram65_checked

def box18909_8_gram46 : Tree 12 := .split 1 0x9051 3 9 (-60865296013238) box18909_8_gram47 box18909_8_gram84
private theorem box18909_8_gram46_checked : box18909_8_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram46_run box18909_8_gram46_left_eq box18909_8_gram46_right_eq box18909_8_gram47_checked box18909_8_gram84_checked

def box18909_8_gram45 : Tree 12 := .split 0 0x0 1 9 (82883089690781) box18909_8_gram46 box18909_8_gram107
private theorem box18909_8_gram45_checked : box18909_8_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram45_run box18909_8_gram45_left_eq box18909_8_gram45_right_eq box18909_8_gram46_checked box18909_8_gram107_checked

def box18909_8_gram19 : Tree 12 := .split 0 0x0 5 9 (-4224970669732) box18909_8_gram20 box18909_8_gram45
private theorem box18909_8_gram19_checked : box18909_8_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram19_run box18909_8_gram19_left_eq box18909_8_gram19_right_eq box18909_8_gram20_checked box18909_8_gram45_checked

def box18909_8_gram1 : Tree 12 := .split 5 0x72536052935150218230 3 9 (-99499557628384) box18909_8_gram2 box18909_8_gram19
private theorem box18909_8_gram1_checked : box18909_8_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram1_run box18909_8_gram1_left_eq box18909_8_gram1_right_eq box18909_8_gram2_checked box18909_8_gram19_checked

def box18909_8_gram155 : Tree 12 := .split 1 0x6397 5 9 (95748910484305) box18909_8_gram156 box18909_8_gram175
private theorem box18909_8_gram155_checked : box18909_8_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram154_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram155_run box18909_8_gram155_left_eq box18909_8_gram155_right_eq box18909_8_gram156_checked box18909_8_gram175_checked

def box18909_8_gram154 : Tree 12 := .split 1 0x6194 3 9 (-68451477373796) box18909_8_gram155 box18909_8_gram186
private theorem box18909_8_gram154_checked : box18909_8_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram153_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram154_run box18909_8_gram154_left_eq box18909_8_gram154_right_eq box18909_8_gram155_checked box18909_8_gram186_checked

def box18909_8_gram195 : Tree 12 := .split 6 0x91747491917474919174a971 3 9 (-68451477373796) box18909_8_gram196 box18909_8_gram215
private theorem box18909_8_gram195_checked : box18909_8_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram153_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram195_run box18909_8_gram195_left_eq box18909_8_gram195_right_eq box18909_8_gram196_checked box18909_8_gram215_checked

def box18909_8_gram153 : Tree 12 := .split 0 0x0 1 9 (82883089690781) box18909_8_gram154 box18909_8_gram195
private theorem box18909_8_gram153_checked : box18909_8_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram152_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram153_run box18909_8_gram153_left_eq box18909_8_gram153_right_eq box18909_8_gram154_checked box18909_8_gram195_checked

def box18909_8_gram270 : Tree 12 := .split 1 0x9532 5 9 (162239660636049) box18909_8_gram271 box18909_8_gram290
private theorem box18909_8_gram270_checked : box18909_8_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram258_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram270_run box18909_8_gram270_left_eq box18909_8_gram270_right_eq box18909_8_gram271_checked box18909_8_gram290_checked

def box18909_8_gram258 : Tree 12 := .split 9 0x917474919174749191747491917474919174 3 9 (-68451477373796) box18909_8_gram259 box18909_8_gram270
private theorem box18909_8_gram258_checked : box18909_8_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram250_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram258_run box18909_8_gram258_left_eq box18909_8_gram258_right_eq box18909_8_gram259_checked box18909_8_gram270_checked

def box18909_8_gram250 : Tree 12 := .split 0 0x0 1 9 (82883089690781) box18909_8_gram251 box18909_8_gram258
private theorem box18909_8_gram250_checked : box18909_8_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram152_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram250_run box18909_8_gram250_left_eq box18909_8_gram250_right_eq box18909_8_gram251_checked box18909_8_gram258_checked

def box18909_8_gram152 : Tree 12 := .split 0 0x0 5 9 (130363674084067) box18909_8_gram153 box18909_8_gram250
private theorem box18909_8_gram152_checked : box18909_8_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram120_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram152_run box18909_8_gram152_left_eq box18909_8_gram152_right_eq box18909_8_gram153_checked box18909_8_gram250_checked

def box18909_8_gram120 : Tree 12 := .split 21 0x321021534210321082302130321021532130321021536052502121303210215321303210215321303210 3 9 (-114671920349500) box18909_8_gram121 box18909_8_gram152
private theorem box18909_8_gram120_checked : box18909_8_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram120_run box18909_8_gram120_left_eq box18909_8_gram120_right_eq box18909_8_gram121_checked box18909_8_gram152_checked

def box18909_8_gram0 : Tree 12 := .split 27 0x215321303210215321303210215321303210215321303210215321303210215321303210215321303210215395314380814021303210 5 9 (61134146884544) box18909_8_gram1 box18909_8_gram120
private theorem box18909_8_gram0_checked : box18909_8_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_start = true :=
  Tree.checkToFrom_split_eq box18909_8_gram0_run box18909_8_gram0_left_eq box18909_8_gram0_right_eq box18909_8_gram1_checked box18909_8_gram120_checked

def box18909_8 : CoherenceTree 12 := .box box18909_8_gram0

theorem box18909_8_checked : box18909_8.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18909_8_gram0)
    box18909_8_start_eq box18909_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
