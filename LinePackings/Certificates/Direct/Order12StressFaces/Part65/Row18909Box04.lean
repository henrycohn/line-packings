module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram201
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.box18909_4_gram216

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_4_gram20 : Tree 12 := .split 1 0x9051 5 9 (-4715758962321) box18909_4_gram21 box18909_4_gram36
private theorem box18909_4_gram20_checked : box18909_4_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram20_run box18909_4_gram20_left_eq box18909_4_gram20_right_eq box18909_4_gram21_checked box18909_4_gram36_checked

def box18909_4_gram19 : Tree 12 := .split 0 0x0 1 9 (80631015484536) box18909_4_gram20 box18909_4_gram75
private theorem box18909_4_gram19_checked : box18909_4_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram19_run box18909_4_gram19_left_eq box18909_4_gram19_right_eq box18909_4_gram20_checked box18909_4_gram75_checked

def box18909_4_gram1 : Tree 12 := .split 18 0x725360525021213032102153823021303210215321304210321021532130321021539351 3 9 (-97332332041698) box18909_4_gram2 box18909_4_gram19
private theorem box18909_4_gram1_checked : box18909_4_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram1_run box18909_4_gram1_left_eq box18909_4_gram1_right_eq box18909_4_gram2_checked box18909_4_gram19_checked

def box18909_4_gram114 : Tree 12 := .split 1 0x6194 3 9 (-64837470614227) box18909_4_gram115 box18909_4_gram134
private theorem box18909_4_gram114_checked : box18909_4_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram113_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram114_run box18909_4_gram114_left_eq box18909_4_gram114_right_eq box18909_4_gram115_checked box18909_4_gram134_checked

def box18909_4_gram143 : Tree 12 := .split 3 0x917474919174 3 9 (-64837470614227) box18909_4_gram144 box18909_4_gram163
private theorem box18909_4_gram143_checked : box18909_4_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram113_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram143_run box18909_4_gram143_left_eq box18909_4_gram143_right_eq box18909_4_gram144_checked box18909_4_gram163_checked

def box18909_4_gram113 : Tree 12 := .split 0 0x0 1 9 (80631015484536) box18909_4_gram114 box18909_4_gram143
private theorem box18909_4_gram113_checked : box18909_4_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram112_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram113_run box18909_4_gram113_left_eq box18909_4_gram113_right_eq box18909_4_gram114_checked box18909_4_gram143_checked

def box18909_4_gram200 : Tree 12 := .split 1 0x9174 3 9 (-64837470614227) box18909_4_gram201 box18909_4_gram216
private theorem box18909_4_gram200_checked : box18909_4_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram194_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram200_run box18909_4_gram200_left_eq box18909_4_gram200_right_eq box18909_4_gram201_checked box18909_4_gram216_checked

def box18909_4_gram194 : Tree 12 := .split 0 0x0 1 9 (80631015484536) box18909_4_gram195 box18909_4_gram200
private theorem box18909_4_gram194_checked : box18909_4_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram112_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram194_run box18909_4_gram194_left_eq box18909_4_gram194_right_eq box18909_4_gram195_checked box18909_4_gram200_checked

def box18909_4_gram112 : Tree 12 := .split 0 0x0 5 9 (128329810684185) box18909_4_gram113 box18909_4_gram194
private theorem box18909_4_gram112_checked : box18909_4_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram84_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram112_run box18909_4_gram112_left_eq box18909_4_gram112_right_eq box18909_4_gram113_checked box18909_4_gram194_checked

def box18909_4_gram84 : Tree 12 := .split 18 0x605250218230213042103210215321303210215321303210215321303210215321303210 3 9 (-111770001300544) box18909_4_gram85 box18909_4_gram112
private theorem box18909_4_gram84_checked : box18909_4_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram84_run box18909_4_gram84_left_eq box18909_4_gram84_right_eq box18909_4_gram85_checked box18909_4_gram112_checked

def box18909_4_gram0 : Tree 12 := .split 14 0x21303210215332102153213032102153a17595314380814021303210 5 9 (53740016632864) box18909_4_gram1 box18909_4_gram84
private theorem box18909_4_gram0_checked : box18909_4_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_start = true :=
  Tree.checkToFrom_split_eq box18909_4_gram0_run box18909_4_gram0_left_eq box18909_4_gram0_right_eq box18909_4_gram1_checked box18909_4_gram84_checked

def box18909_4 : CoherenceTree 12 := .box box18909_4_gram0

theorem box18909_4_checked : box18909_4.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box18909_4_gram0)
    box18909_4_start_eq box18909_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
