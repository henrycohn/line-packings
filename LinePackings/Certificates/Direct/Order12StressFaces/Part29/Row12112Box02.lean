module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram174
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram272
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram302
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram309
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram324
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram347
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.box12112_2_gram394

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_2_gram133 : Tree 12 := .split 0 0x0 2 3 (46007444856263) box12112_2_gram134 box12112_2_gram155
private theorem box12112_2_gram133_checked : box12112_2_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram133_run box12112_2_gram133_left_eq box12112_2_gram133_right_eq box12112_2_gram134_checked box12112_2_gram155_checked

def box12112_2_gram103 : Tree 12 := .split 1 0x6130 2 8 (-156926711306594) box12112_2_gram104 box12112_2_gram133
private theorem box12112_2_gram103_checked : box12112_2_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram59_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram103_run box12112_2_gram103_left_eq box12112_2_gram103_right_eq box12112_2_gram104_checked box12112_2_gram133_checked

def box12112_2_gram59 : Tree 12 := .split 1 0x6032 3 6 (-38262903259016) box12112_2_gram60 box12112_2_gram103
private theorem box12112_2_gram59_checked : box12112_2_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram59_run box12112_2_gram59_left_eq box12112_2_gram59_right_eq box12112_2_gram60_checked box12112_2_gram103_checked

def box12112_2_gram58 : Tree 12 := .split 1 0x3280 2 3 (77334155482886) box12112_2_gram59 box12112_2_gram174
private theorem box12112_2_gram58_checked : box12112_2_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram58_run box12112_2_gram58_left_eq box12112_2_gram58_right_eq box12112_2_gram59_checked box12112_2_gram174_checked

def box12112_2_gram175 : Tree 12 := .split 0 0x0 2 3 (81446250295613) box12112_2_gram176 box12112_2_gram229
private theorem box12112_2_gram175_checked : box12112_2_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram175_run box12112_2_gram175_left_eq box12112_2_gram175_right_eq box12112_2_gram176_checked box12112_2_gram229_checked

def box12112_2_gram57 : Tree 12 := .split 0 0x0 2 8 (-109511385614276) box12112_2_gram58 box12112_2_gram175
private theorem box12112_2_gram57_checked : box12112_2_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram57_run box12112_2_gram57_left_eq box12112_2_gram57_right_eq box12112_2_gram58_checked box12112_2_gram175_checked

def box12112_2_gram1 : Tree 12 := .split 0 0x0 3 6 (-86783891310601) box12112_2_gram2 box12112_2_gram57
private theorem box12112_2_gram1_checked : box12112_2_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram1_run box12112_2_gram1_left_eq box12112_2_gram1_right_eq box12112_2_gram2_checked box12112_2_gram57_checked

def box12112_2_gram254 : Tree 12 := .split 2 0x61306032 2 8 (-156926711306594) box12112_2_gram255 box12112_2_gram272
private theorem box12112_2_gram254_checked : box12112_2_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram253_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram254_run box12112_2_gram254_left_eq box12112_2_gram254_right_eq box12112_2_gram255_checked box12112_2_gram272_checked

def box12112_2_gram301 : Tree 12 := .split 1 0x6130 2 8 (-156926711306594) box12112_2_gram302 box12112_2_gram309
private theorem box12112_2_gram301_checked : box12112_2_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram253_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram301_run box12112_2_gram301_left_eq box12112_2_gram301_right_eq box12112_2_gram302_checked box12112_2_gram309_checked

def box12112_2_gram253 : Tree 12 := .split 0 0x0 3 6 (58779072844155) box12112_2_gram254 box12112_2_gram301
private theorem box12112_2_gram253_checked : box12112_2_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram252_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram253_run box12112_2_gram253_left_eq box12112_2_gram253_right_eq box12112_2_gram254_checked box12112_2_gram301_checked

def box12112_2_gram252 : Tree 12 := .split 0 0x0 2 3 (77334155482886) box12112_2_gram253 box12112_2_gram324
private theorem box12112_2_gram252_checked : box12112_2_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram251_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram252_run box12112_2_gram252_left_eq box12112_2_gram252_right_eq box12112_2_gram253_checked box12112_2_gram324_checked

def box12112_2_gram251 : Tree 12 := .split 0 0x0 2 8 (-109511385614276) box12112_2_gram252 box12112_2_gram347
private theorem box12112_2_gram251_checked : box12112_2_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram250_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram251_run box12112_2_gram251_left_eq box12112_2_gram251_right_eq box12112_2_gram252_checked box12112_2_gram347_checked

def box12112_2_gram250 : Tree 12 := .split 0 0x0 3 6 (107300060895741) box12112_2_gram251 box12112_2_gram394
private theorem box12112_2_gram250_checked : box12112_2_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram250_run box12112_2_gram250_left_eq box12112_2_gram250_right_eq box12112_2_gram251_checked box12112_2_gram394_checked

def box12112_2_gram0 : Tree 12 := .split 3 0x3210b3874031 3 6 (10258084792570) box12112_2_gram1 box12112_2_gram250
private theorem box12112_2_gram0_checked : box12112_2_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_start = true :=
  Tree.checkToFrom_split_eq box12112_2_gram0_run box12112_2_gram0_left_eq box12112_2_gram0_right_eq box12112_2_gram1_checked box12112_2_gram250_checked

def box12112_2 : CoherenceTree 12 := .box box12112_2_gram0

theorem box12112_2_checked : box12112_2.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (204157319045446, 204342036998912) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204342036998912)) (t := box12112_2_gram0)
    box12112_2_start_eq box12112_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
