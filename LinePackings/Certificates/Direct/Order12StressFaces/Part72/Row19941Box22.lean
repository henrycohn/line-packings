module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram257
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram286
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram322
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram323
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram363
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.box19941_22_gram396

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_22_gram12 : Tree 12 := .split 3 0x817393b887b3 1 11 (48313523612990) box19941_22_gram13 box19941_22_gram38
private theorem box19941_22_gram12_checked : box19941_22_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram12_run box19941_22_gram12_left_eq box19941_22_gram12_right_eq box19941_22_gram13_checked box19941_22_gram38_checked

def box19941_22_gram85 : Tree 12 := .split 0 0x0 4 11 (48313523612990) box19941_22_gram86 box19941_22_gram107
private theorem box19941_22_gram85_checked : box19941_22_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram85_run box19941_22_gram85_left_eq box19941_22_gram85_right_eq box19941_22_gram86_checked box19941_22_gram107_checked

def box19941_22_gram57 : Tree 12 := .split 0 0x0 1 11 (48313523612990) box19941_22_gram58 box19941_22_gram85
private theorem box19941_22_gram57_checked : box19941_22_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram57_run box19941_22_gram57_left_eq box19941_22_gram57_right_eq box19941_22_gram58_checked box19941_22_gram85_checked

def box19941_22_gram11 : Tree 12 := .split 1 0x4251 3 11 (-139583736444562) box19941_22_gram12 box19941_22_gram57
private theorem box19941_22_gram11_checked : box19941_22_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram11_run box19941_22_gram11_left_eq box19941_22_gram11_right_eq box19941_22_gram12_checked box19941_22_gram57_checked

def box19941_22_gram122 : Tree 12 := .split 1 0xa1b4 3 11 (-139583736444562) box19941_22_gram123 box19941_22_gram124
private theorem box19941_22_gram122_checked : box19941_22_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram122_run box19941_22_gram122_left_eq box19941_22_gram122_right_eq box19941_22_gram123_checked box19941_22_gram124_checked

def box19941_22_gram10 : Tree 12 := .split 0 0x0 4 11 (71131076820883) box19941_22_gram11 box19941_22_gram122
private theorem box19941_22_gram10_checked : box19941_22_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram10_run box19941_22_gram10_left_eq box19941_22_gram10_right_eq box19941_22_gram11_checked box19941_22_gram122_checked

def box19941_22_gram4 : Tree 12 := .split 0 0x0 3 11 (-162401289652455) box19941_22_gram5 box19941_22_gram10
private theorem box19941_22_gram4_checked : box19941_22_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram4_run box19941_22_gram4_left_eq box19941_22_gram4_right_eq box19941_22_gram5_checked box19941_22_gram10_checked

def box19941_22_gram147 : Tree 12 := .split 0 0x0 4 11 (71131076820883) box19941_22_gram148 box19941_22_gram171
private theorem box19941_22_gram147_checked : box19941_22_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram147_run box19941_22_gram147_left_eq box19941_22_gram147_right_eq box19941_22_gram148_checked box19941_22_gram171_checked

def box19941_22_gram3 : Tree 12 := .split 0 0x0 1 11 (71131076820883) box19941_22_gram4 box19941_22_gram147
private theorem box19941_22_gram3_checked : box19941_22_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram3_run box19941_22_gram3_left_eq box19941_22_gram3_right_eq box19941_22_gram4_checked box19941_22_gram147_checked

def box19941_22_gram2 : Tree 12 := .split 1 0x93b8 4 11 (116766183236669) box19941_22_gram3 box19941_22_gram178
private theorem box19941_22_gram2_checked : box19941_22_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram2_run box19941_22_gram2_left_eq box19941_22_gram2_right_eq box19941_22_gram3_checked box19941_22_gram178_checked

def box19941_22_gram256 : Tree 12 := .split 0 0x0 1 11 (93948630028776) box19941_22_gram257 box19941_22_gram286
private theorem box19941_22_gram256_checked : box19941_22_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram255_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram256_run box19941_22_gram256_left_eq box19941_22_gram256_right_eq box19941_22_gram257_checked box19941_22_gram286_checked

def box19941_22_gram255 : Tree 12 := .split 0 0x0 4 11 (71131076820883) box19941_22_gram256 box19941_22_gram303
private theorem box19941_22_gram255_checked : box19941_22_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram254_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram255_run box19941_22_gram255_left_eq box19941_22_gram255_right_eq box19941_22_gram256_checked box19941_22_gram303_checked

def box19941_22_gram254 : Tree 12 := .split 0 0x0 3 11 (-71131076820884) box19941_22_gram255 box19941_22_gram322
private theorem box19941_22_gram254_checked : box19941_22_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram194_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram254_run box19941_22_gram254_left_eq box19941_22_gram254_right_eq box19941_22_gram255_checked box19941_22_gram322_checked

def box19941_22_gram194 : Tree 12 := .split 0 0x0 1 11 (71131076820883) box19941_22_gram195 box19941_22_gram254
private theorem box19941_22_gram194_checked : box19941_22_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram193_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram194_run box19941_22_gram194_left_eq box19941_22_gram194_right_eq box19941_22_gram195_checked box19941_22_gram254_checked

def box19941_22_gram193 : Tree 12 := .split 1 0xb083 4 11 (116766183236669) box19941_22_gram194 box19941_22_gram323
private theorem box19941_22_gram193_checked : box19941_22_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram193_run box19941_22_gram193_left_eq box19941_22_gram193_right_eq box19941_22_gram194_checked box19941_22_gram323_checked

def box19941_22_gram1 : Tree 12 := .split 27 0x657121306320612032107253615321536052753260325021823021303210215321303210215321303210215321303210215321303210 3 11 (-116766183236669) box19941_22_gram2 box19941_22_gram193
private theorem box19941_22_gram1_checked : box19941_22_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram1_run box19941_22_gram1_left_eq box19941_22_gram1_right_eq box19941_22_gram2_checked box19941_22_gram193_checked

def box19941_22_gram362 : Tree 12 := .split 28 0x6571612072536153605275326032b25150212130421032102153213032102153213032102153213032102153213032102153b35121303210 4 11 (116766183236669) box19941_22_gram363 box19941_22_gram396
private theorem box19941_22_gram362_checked : box19941_22_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram362_run box19941_22_gram362_left_eq box19941_22_gram362_right_eq box19941_22_gram363_checked box19941_22_gram396_checked

def box19941_22_gram0 : Tree 12 := .split 13 0x2130321021532130321021532130321021534371753121303210 1 11 (116766183236669) box19941_22_gram1 box19941_22_gram362
private theorem box19941_22_gram0_checked : box19941_22_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_start = true :=
  Tree.checkToFrom_split_eq box19941_22_gram0_run box19941_22_gram0_left_eq box19941_22_gram0_right_eq box19941_22_gram1_checked box19941_22_gram362_checked

def box19941_22 : CoherenceTree 12 := .box box19941_22_gram0

theorem box19941_22_checked : box19941_22.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (207851678114774, 208036396068240) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208036396068240)) (t := box19941_22_gram0)
    box19941_22_start_eq box19941_22_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
