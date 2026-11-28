module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.box19941_12_gram242

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_12_gram19 : Tree 12 := .split 0 0x0 3 11 (-136392300865727) box19941_12_gram20 box19941_12_gram51
private theorem box19941_12_gram19_checked : box19941_12_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram19_run box19941_12_gram19_left_eq box19941_12_gram19_right_eq box19941_12_gram20_checked box19941_12_gram51_checked

def box19941_12_gram18 : Tree 12 := .split 0 0x0 4 11 (66595385197877) box19941_12_gram19 box19941_12_gram92
private theorem box19941_12_gram18_checked : box19941_12_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram18_run box19941_12_gram18_left_eq box19941_12_gram18_right_eq box19941_12_gram19_checked box19941_12_gram92_checked

def box19941_12_gram4 : Tree 12 := .split 1 0xb731 3 11 (-159657939421677) box19941_12_gram5 box19941_12_gram18
private theorem box19941_12_gram4_checked : box19941_12_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram4_run box19941_12_gram4_left_eq box19941_12_gram4_right_eq box19941_12_gram5_checked box19941_12_gram18_checked

def box19941_12_gram112 : Tree 12 := .split 0 0x0 1 11 (89861023753827) box19941_12_gram113 box19941_12_gram132
private theorem box19941_12_gram112_checked : box19941_12_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram112_run box19941_12_gram112_left_eq box19941_12_gram112_right_eq box19941_12_gram113_checked box19941_12_gram132_checked

def box19941_12_gram110 : Tree 12 := .split 0 0x0 3 11 (-138910317425640) box19941_12_gram111 box19941_12_gram112
private theorem box19941_12_gram110_checked : box19941_12_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram110_run box19941_12_gram110_left_eq box19941_12_gram110_right_eq box19941_12_gram111_checked box19941_12_gram112_checked

def box19941_12_gram109 : Tree 12 := .split 1 0xb731 4 11 (66595385197877) box19941_12_gram110 box19941_12_gram135
private theorem box19941_12_gram109_checked : box19941_12_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram109_run box19941_12_gram109_left_eq box19941_12_gram109_right_eq box19941_12_gram110_checked box19941_12_gram135_checked

def box19941_12_gram3 : Tree 12 := .split 0 0x0 1 11 (66595385197877) box19941_12_gram4 box19941_12_gram109
private theorem box19941_12_gram3_checked : box19941_12_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram3_run box19941_12_gram3_left_eq box19941_12_gram3_right_eq box19941_12_gram4_checked box19941_12_gram109_checked

def box19941_12_gram2 : Tree 12 := .split 1 0x93b8 4 11 (113126662309777) box19941_12_gram3 box19941_12_gram142
private theorem box19941_12_gram2_checked : box19941_12_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram2_run box19941_12_gram2_left_eq box19941_12_gram2_right_eq box19941_12_gram3_checked box19941_12_gram142_checked

def box19941_12_gram1 : Tree 12 := .split 24 0x657163208230213061204210321072536153215360526032502121303210215321303210215321303210215321303210 3 11 (-113126662309777) box19941_12_gram2 box19941_12_gram159
private theorem box19941_12_gram1_checked : box19941_12_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram1_run box19941_12_gram1_left_eq box19941_12_gram1_right_eq box19941_12_gram2_checked box19941_12_gram159_checked

def box19941_12_gram0 : Tree 12 := .split 19 0x21303210215332102153213032102153213032102153213032102153b6523251753121303210 1 11 (113126662309777) box19941_12_gram1 box19941_12_gram242
private theorem box19941_12_gram0_checked : box19941_12_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_start = true :=
  Tree.checkToFrom_split_eq box19941_12_gram0_run box19941_12_gram0_left_eq box19941_12_gram0_right_eq box19941_12_gram1_checked box19941_12_gram242_checked

def box19941_12 : CoherenceTree 12 := .box box19941_12_gram0

theorem box19941_12_checked : box19941_12.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (206004498580110, 206189216533576) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206189216533576)) (t := box19941_12_gram0)
    box19941_12_start_eq box19941_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
