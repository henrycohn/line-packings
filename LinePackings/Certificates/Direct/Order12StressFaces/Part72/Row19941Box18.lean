module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram239
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram254
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.box19941_18_gram326

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_18_gram12 : Tree 12 := .split 3 0xb652b052b251 3 11 (-138304980232202) box19941_18_gram13 box19941_18_gram28
private theorem box19941_18_gram12_checked : box19941_18_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram12_run box19941_18_gram12_left_eq box19941_18_gram12_right_eq box19941_18_gram13_checked box19941_18_gram28_checked

def box19941_18_gram51 : Tree 12 := .split 0 0x0 3 11 (-138304980232202) box19941_18_gram52 box19941_18_gram71
private theorem box19941_18_gram51_checked : box19941_18_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram51_run box19941_18_gram51_left_eq box19941_18_gram51_right_eq box19941_18_gram52_checked box19941_18_gram71_checked

def box19941_18_gram11 : Tree 12 := .split 0 0x0 1 11 (46314921535971) box19941_18_gram12 box19941_18_gram51
private theorem box19941_18_gram11_checked : box19941_18_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram11_run box19941_18_gram11_left_eq box19941_18_gram11_right_eq box19941_18_gram12_checked box19941_18_gram51_checked

def box19941_18_gram10 : Tree 12 := .split 0 0x0 4 11 (69312436210029) box19941_18_gram11 box19941_18_gram96
private theorem box19941_18_gram10_checked : box19941_18_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram10_run box19941_18_gram10_left_eq box19941_18_gram10_right_eq box19941_18_gram11_checked box19941_18_gram96_checked

def box19941_18_gram4 : Tree 12 := .split 0 0x0 3 11 (-161302494906259) box19941_18_gram5 box19941_18_gram10
private theorem box19941_18_gram4_checked : box19941_18_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram4_run box19941_18_gram4_left_eq box19941_18_gram4_right_eq box19941_18_gram5_checked box19941_18_gram10_checked

def box19941_18_gram121 : Tree 12 := .split 4 0xb652b251b051b731 4 11 (46314921535971) box19941_18_gram122 box19941_18_gram133
private theorem box19941_18_gram121_checked : box19941_18_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram121_run box19941_18_gram121_left_eq box19941_18_gram121_right_eq box19941_18_gram122_checked box19941_18_gram133_checked

def box19941_18_gram120 : Tree 12 := .split 0 0x0 1 11 (92309950884086) box19941_18_gram121 box19941_18_gram144
private theorem box19941_18_gram120_checked : box19941_18_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram119_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram120_run box19941_18_gram120_left_eq box19941_18_gram120_right_eq box19941_18_gram121_checked box19941_18_gram144_checked

def box19941_18_gram119 : Tree 12 := .split 1 0xb731 4 11 (69312436210029) box19941_18_gram120 box19941_18_gram145
private theorem box19941_18_gram119_checked : box19941_18_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram119_run box19941_18_gram119_left_eq box19941_18_gram119_right_eq box19941_18_gram120_checked box19941_18_gram145_checked

def box19941_18_gram3 : Tree 12 := .split 0 0x0 1 11 (69312436210029) box19941_18_gram4 box19941_18_gram119
private theorem box19941_18_gram3_checked : box19941_18_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram3_run box19941_18_gram3_left_eq box19941_18_gram3_right_eq box19941_18_gram4_checked box19941_18_gram119_checked

def box19941_18_gram2 : Tree 12 := .split 1 0x93b8 4 11 (115307465558144) box19941_18_gram3 box19941_18_gram150
private theorem box19941_18_gram2_checked : box19941_18_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram2_run box19941_18_gram2_left_eq box19941_18_gram2_right_eq box19941_18_gram3_checked box19941_18_gram150_checked

def box19941_18_gram206 : Tree 12 := .split 0 0x0 1 11 (92309950884086) box19941_18_gram207 box19941_18_gram224
private theorem box19941_18_gram206_checked : box19941_18_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram205_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram206_run box19941_18_gram206_left_eq box19941_18_gram206_right_eq box19941_18_gram207_checked box19941_18_gram224_checked

def box19941_18_gram205 : Tree 12 := .split 0 0x0 4 11 (69312436210029) box19941_18_gram206 box19941_18_gram239
private theorem box19941_18_gram205_checked : box19941_18_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram205_run box19941_18_gram205_left_eq box19941_18_gram205_right_eq box19941_18_gram206_checked box19941_18_gram239_checked

def box19941_18_gram204 : Tree 12 := .split 1 0xb051 3 11 (-69312436210029) box19941_18_gram205 box19941_18_gram254
private theorem box19941_18_gram204_checked : box19941_18_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram166_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram204_run box19941_18_gram204_left_eq box19941_18_gram204_right_eq box19941_18_gram205_checked box19941_18_gram254_checked

def box19941_18_gram166 : Tree 12 := .split 0 0x0 1 11 (69312436210029) box19941_18_gram167 box19941_18_gram204
private theorem box19941_18_gram166_checked : box19941_18_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram165_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram166_run box19941_18_gram166_left_eq box19941_18_gram166_right_eq box19941_18_gram167_checked box19941_18_gram204_checked

def box19941_18_gram165 : Tree 12 := .split 1 0xb083 4 11 (115307465558144) box19941_18_gram166 box19941_18_gram255
private theorem box19941_18_gram165_checked : box19941_18_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram165_run box19941_18_gram165_left_eq box19941_18_gram165_right_eq box19941_18_gram166_checked box19941_18_gram255_checked

def box19941_18_gram1 : Tree 12 := .split 25 0x6120615360328230632042103210725360525021213032102153213032102153213032102153753221303210215321303210 3 11 (-115307465558144) box19941_18_gram2 box19941_18_gram165
private theorem box19941_18_gram1_checked : box19941_18_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram1_run box19941_18_gram1_left_eq box19941_18_gram1_right_eq box19941_18_gram2_checked box19941_18_gram165_checked

def box19941_18_gram288 : Tree 12 := .split 26 0x6032657161203210605275325021213032107253615321536032213032102153213032102153213032102153b351b25121303210 4 11 (115307465558144) box19941_18_gram289 box19941_18_gram326
private theorem box19941_18_gram288_checked : box19941_18_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram288_run box19941_18_gram288_left_eq box19941_18_gram288_right_eq box19941_18_gram289_checked box19941_18_gram326_checked

def box19941_18_gram0 : Tree 12 := .split 14 0x2130321021533210215321303210215332102153b652753121303210 1 11 (115307465558144) box19941_18_gram1 box19941_18_gram288
private theorem box19941_18_gram0_checked : box19941_18_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_start = true :=
  Tree.checkToFrom_split_eq box19941_18_gram0_run box19941_18_gram0_left_eq box19941_18_gram0_right_eq box19941_18_gram1_checked box19941_18_gram288_checked

def box19941_18 : CoherenceTree 12 := .box box19941_18_gram0

theorem box19941_18_checked : box19941_18.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (207112806300908, 207297524254374) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207297524254374)) (t := box19941_18_gram0)
    box19941_18_start_eq box19941_18_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
