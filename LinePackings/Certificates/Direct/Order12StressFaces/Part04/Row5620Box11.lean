module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.box5620_11_gram152

/-! # Gram checks for row 5620 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_11_gram13 : Tree 12 := .split 3 0x726383967693 7 9 (-185380471069631) box5620_11_gram14 box5620_11_gram25
private theorem box5620_11_gram13_checked : box5620_11_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram13_run box5620_11_gram13_left_eq box5620_11_gram13_right_eq box5620_11_gram14_checked box5620_11_gram25_checked

def box5620_11_gram5 : Tree 12 := .split 0 0x0 3 9 (-168729372241423) box5620_11_gram6 box5620_11_gram13
private theorem box5620_11_gram5_checked : box5620_11_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram5_run box5620_11_gram5_left_eq box5620_11_gram5_right_eq box5620_11_gram6_checked box5620_11_gram13_checked

def box5620_11_gram4 : Tree 12 := .split 1 0xa397 1 9 (66840863519282) box5620_11_gram5 box5620_11_gram40
private theorem box5620_11_gram4_checked : box5620_11_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram4_run box5620_11_gram4_left_eq box5620_11_gram4_right_eq box5620_11_gram5_checked box5620_11_gram40_checked

def box5620_11_gram50 : Tree 12 := .split 2 0x83969063 7 9 (-139699185165479) box5620_11_gram51 box5620_11_gram70
private theorem box5620_11_gram50_checked : box5620_11_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram50_run box5620_11_gram50_left_eq box5620_11_gram50_right_eq box5620_11_gram51_checked box5620_11_gram70_checked

def box5620_11_gram42 : Tree 12 := .split 0 0x0 3 9 (-168729372241423) box5620_11_gram43 box5620_11_gram50
private theorem box5620_11_gram42_checked : box5620_11_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram42_run box5620_11_gram42_left_eq box5620_11_gram42_right_eq box5620_11_gram43_checked box5620_11_gram50_checked

def box5620_11_gram41 : Tree 12 := .split 1 0x7263 1 9 (66840863519282) box5620_11_gram42 box5620_11_gram85
private theorem box5620_11_gram41_checked : box5620_11_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram41_run box5620_11_gram41_left_eq box5620_11_gram41_right_eq box5620_11_gram42_checked box5620_11_gram85_checked

def box5620_11_gram3 : Tree 12 := .split 1 0x9843 7 9 (-162539828117555) box5620_11_gram4 box5620_11_gram41
private theorem box5620_11_gram3_checked : box5620_11_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram3_run box5620_11_gram3_left_eq box5620_11_gram3_right_eq box5620_11_gram4_checked box5620_11_gram41_checked

def box5620_11_gram2 : Tree 12 := .split 0 0x0 3 9 (-129237630461139) box5620_11_gram3 box5620_11_gram86
private theorem box5620_11_gram2_checked : box5620_11_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram2_run box5620_11_gram2_left_eq box5620_11_gram2_right_eq box5620_11_gram3_checked box5620_11_gram86_checked

def box5620_11_gram1 : Tree 12 := .split 20 0x32109162213032613210826321303210603232612130321032612130321032612130321032612130 1 9 (108185756633466) box5620_11_gram2 box5620_11_gram93
private theorem box5620_11_gram1_checked : box5620_11_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram1_run box5620_11_gram1_left_eq box5620_11_gram1_right_eq box5620_11_gram2_checked box5620_11_gram93_checked

def box5620_11_gram98 : Tree 12 := .split 0 0x0 3 9 (-168729372241423) box5620_11_gram99 box5620_11_gram104
private theorem box5620_11_gram98_checked : box5620_11_gram98.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram98_run box5620_11_gram98_left_eq box5620_11_gram98_right_eq box5620_11_gram99_checked box5620_11_gram104_checked

def box5620_11_gram97 : Tree 12 := .split 0 0x0 1 9 (66840863519282) box5620_11_gram98 box5620_11_gram133
private theorem box5620_11_gram97_checked : box5620_11_gram97.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram97_run box5620_11_gram97_left_eq box5620_11_gram97_right_eq box5620_11_gram98_checked box5620_11_gram133_checked

def box5620_11_gram96 : Tree 12 := .split 2 0x72639843 7 9 (-71177256309251) box5620_11_gram97 box5620_11_gram134
private theorem box5620_11_gram96_checked : box5620_11_gram96.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram96_run box5620_11_gram96_left_eq box5620_11_gram96_right_eq box5620_11_gram97_checked box5620_11_gram134_checked

def box5620_11_gram95 : Tree 12 := .split 0 0x0 3 9 (-129237630461139) box5620_11_gram96 box5620_11_gram145
private theorem box5620_11_gram95_checked : box5620_11_gram95.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram95_run box5620_11_gram95_left_eq box5620_11_gram95_right_eq box5620_11_gram96_checked box5620_11_gram145_checked

def box5620_11_gram94 : Tree 12 := .split 19 0x3210916221308263326121303210603221303210326121303210326121303210326121303210 1 9 (108185756633466) box5620_11_gram95 box5620_11_gram152
private theorem box5620_11_gram94_checked : box5620_11_gram94.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram94_run box5620_11_gram94_left_eq box5620_11_gram94_right_eq box5620_11_gram95_checked box5620_11_gram152_checked

def box5620_11_gram0 : Tree 12 := .split 2 0xa2956592 7 9 (-116858542213403) box5620_11_gram1 box5620_11_gram94
private theorem box5620_11_gram0_checked : box5620_11_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_start = true :=
  Tree.checkToFrom_split_eq box5620_11_gram0_run box5620_11_gram0_left_eq box5620_11_gram0_right_eq box5620_11_gram1_checked box5620_11_gram94_checked

def box5620_11 : CoherenceTree 12 := .box box5620_11_gram0

theorem box5620_11_checked : box5620_11.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5620_11_gram0)
    box5620_11_start_eq box5620_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
