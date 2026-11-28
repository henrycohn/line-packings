module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram197
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram244
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram245
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram279
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.box19941_19_gram316

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_19_gram12 : Tree 12 := .split 2 0xb052b251 3 11 (-138624396537689) box19941_19_gram13 box19941_19_gram28
private theorem box19941_19_gram12_checked : box19941_19_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram12_run box19941_19_gram12_left_eq box19941_19_gram12_right_eq box19941_19_gram13_checked box19941_19_gram28_checked

def box19941_19_gram45 : Tree 12 := .split 0 0x0 3 11 (-138624396537689) box19941_19_gram46 box19941_19_gram67
private theorem box19941_19_gram45_checked : box19941_19_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram45_run box19941_19_gram45_left_eq box19941_19_gram45_right_eq box19941_19_gram46_checked box19941_19_gram67_checked

def box19941_19_gram11 : Tree 12 := .split 0 0x0 1 11 (46813935644152) box19941_19_gram12 box19941_19_gram45
private theorem box19941_19_gram11_checked : box19941_19_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram11_run box19941_19_gram11_left_eq box19941_19_gram11_right_eq box19941_19_gram12_checked box19941_19_gram45_checked

def box19941_19_gram10 : Tree 12 := .split 0 0x0 4 11 (69766550867536) box19941_19_gram11 box19941_19_gram92
private theorem box19941_19_gram10_checked : box19941_19_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram10_run box19941_19_gram10_left_eq box19941_19_gram10_right_eq box19941_19_gram11_checked box19941_19_gram92_checked

def box19941_19_gram4 : Tree 12 := .split 0 0x0 3 11 (-161577011761073) box19941_19_gram5 box19941_19_gram10
private theorem box19941_19_gram4_checked : box19941_19_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram4_run box19941_19_gram4_left_eq box19941_19_gram4_right_eq box19941_19_gram5_checked box19941_19_gram10_checked

def box19941_19_gram115 : Tree 12 := .split 1 0xb652 4 11 (46813935644152) box19941_19_gram116 box19941_19_gram127
private theorem box19941_19_gram115_checked : box19941_19_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram115_run box19941_19_gram115_left_eq box19941_19_gram115_right_eq box19941_19_gram116_checked box19941_19_gram127_checked

def box19941_19_gram114 : Tree 12 := .split 0 0x0 1 11 (92719166090920) box19941_19_gram115 box19941_19_gram138
private theorem box19941_19_gram114_checked : box19941_19_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram114_run box19941_19_gram114_left_eq box19941_19_gram114_right_eq box19941_19_gram115_checked box19941_19_gram138_checked

def box19941_19_gram113 : Tree 12 := .split 1 0xb731 4 11 (69766550867536) box19941_19_gram114 box19941_19_gram139
private theorem box19941_19_gram113_checked : box19941_19_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram113_run box19941_19_gram113_left_eq box19941_19_gram113_right_eq box19941_19_gram114_checked box19941_19_gram139_checked

def box19941_19_gram3 : Tree 12 := .split 0 0x0 1 11 (69766550867536) box19941_19_gram4 box19941_19_gram113
private theorem box19941_19_gram3_checked : box19941_19_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram3_run box19941_19_gram3_left_eq box19941_19_gram3_right_eq box19941_19_gram4_checked box19941_19_gram113_checked

def box19941_19_gram2 : Tree 12 := .split 1 0x93b8 4 11 (115671781314304) box19941_19_gram3 box19941_19_gram144
private theorem box19941_19_gram2_checked : box19941_19_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram2_run box19941_19_gram2_left_eq box19941_19_gram2_right_eq box19941_19_gram3_checked box19941_19_gram144_checked

def box19941_19_gram196 : Tree 12 := .split 0 0x0 1 11 (92719166090920) box19941_19_gram197 box19941_19_gram214
private theorem box19941_19_gram196_checked : box19941_19_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram195_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram196_run box19941_19_gram196_left_eq box19941_19_gram196_right_eq box19941_19_gram197_checked box19941_19_gram214_checked

def box19941_19_gram195 : Tree 12 := .split 0 0x0 4 11 (69766550867536) box19941_19_gram196 box19941_19_gram229
private theorem box19941_19_gram195_checked : box19941_19_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram161_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram195_run box19941_19_gram195_left_eq box19941_19_gram195_right_eq box19941_19_gram196_checked box19941_19_gram229_checked

def box19941_19_gram161 : Tree 12 := .split 0 0x0 1 11 (69766550867536) box19941_19_gram162 box19941_19_gram195
private theorem box19941_19_gram161_checked : box19941_19_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram160_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram161_run box19941_19_gram161_left_eq box19941_19_gram161_right_eq box19941_19_gram162_checked box19941_19_gram195_checked

def box19941_19_gram160 : Tree 12 := .split 0 0x0 3 11 (-69766550867537) box19941_19_gram161 box19941_19_gram244
private theorem box19941_19_gram160_checked : box19941_19_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram159_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram160_run box19941_19_gram160_left_eq box19941_19_gram160_right_eq box19941_19_gram161_checked box19941_19_gram244_checked

def box19941_19_gram159 : Tree 12 := .split 1 0xb083 4 11 (115671781314304) box19941_19_gram160 box19941_19_gram245
private theorem box19941_19_gram159_checked : box19941_19_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram159_run box19941_19_gram159_left_eq box19941_19_gram159_right_eq box19941_19_gram160_checked box19941_19_gram245_checked

def box19941_19_gram1 : Tree 12 := .split 31 0x6120725375326032657182306320612032106153215360326320421032106052502121303210215321303210215321303210215321303210215321303210 3 11 (-115671781314305) box19941_19_gram2 box19941_19_gram159
private theorem box19941_19_gram1_checked : box19941_19_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram1_run box19941_19_gram1_left_eq box19941_19_gram1_right_eq box19941_19_gram2_checked box19941_19_gram159_checked

def box19941_19_gram278 : Tree 12 := .split 29 0x612060326571b251612032106153215360527532603250212130632032102153213032102153321021536052213032102153b351502121303210 4 11 (115671781314304) box19941_19_gram279 box19941_19_gram316
private theorem box19941_19_gram278_checked : box19941_19_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram278_run box19941_19_gram278_left_eq box19941_19_gram278_right_eq box19941_19_gram279_checked box19941_19_gram316_checked

def box19941_19_gram0 : Tree 12 := .split 14 0x21303210215332102153213032102153321021533251753121303210 1 11 (115671781314304) box19941_19_gram1 box19941_19_gram278
private theorem box19941_19_gram0_checked : box19941_19_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_start = true :=
  Tree.checkToFrom_split_eq box19941_19_gram0_run box19941_19_gram0_left_eq box19941_19_gram0_right_eq box19941_19_gram1_checked box19941_19_gram278_checked

def box19941_19 : CoherenceTree 12 := .box box19941_19_gram0

theorem box19941_19_checked : box19941_19.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (207297524254374, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (207297524254374, 207482242207841)) (t := box19941_19_gram0)
    box19941_19_start_eq box19941_19_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
