module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram237
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram280
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram310
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram319
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram336
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram359
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.box12112_3_gram408

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_3_gram135 : Tree 12 := .split 0 0x0 2 3 (46295951994433) box12112_3_gram136 box12112_3_gram157
private theorem box12112_3_gram135_checked : box12112_3_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram135_run box12112_3_gram135_left_eq box12112_3_gram135_right_eq box12112_3_gram136_checked box12112_3_gram157_checked

def box12112_3_gram103 : Tree 12 := .split 1 0x6130 2 8 (-157199288622897) box12112_3_gram104 box12112_3_gram135
private theorem box12112_3_gram103_checked : box12112_3_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram59_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram103_run box12112_3_gram103_left_eq box12112_3_gram103_right_eq box12112_3_gram104_checked box12112_3_gram135_checked

def box12112_3_gram59 : Tree 12 := .split 1 0x6032 3 6 (-37811385701198) box12112_3_gram60 box12112_3_gram103
private theorem box12112_3_gram59_checked : box12112_3_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram59_run box12112_3_gram59_left_eq box12112_3_gram59_right_eq box12112_3_gram60_checked box12112_3_gram103_checked

def box12112_3_gram58 : Tree 12 := .split 1 0x3280 2 3 (77375014354418) box12112_3_gram59 box12112_3_gram176
private theorem box12112_3_gram58_checked : box12112_3_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram58_run box12112_3_gram58_left_eq box12112_3_gram58_right_eq box12112_3_gram59_checked box12112_3_gram176_checked

def box12112_3_gram177 : Tree 12 := .split 0 0x0 2 3 (81848427330980) box12112_3_gram178 box12112_3_gram237
private theorem box12112_3_gram177_checked : box12112_3_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram177_run box12112_3_gram177_left_eq box12112_3_gram177_right_eq box12112_3_gram178_checked box12112_3_gram237_checked

def box12112_3_gram57 : Tree 12 := .split 0 0x0 2 8 (-109871822293414) box12112_3_gram58 box12112_3_gram177
private theorem box12112_3_gram57_checked : box12112_3_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram57_run box12112_3_gram57_left_eq box12112_3_gram57_right_eq box12112_3_gram58_checked box12112_3_gram177_checked

def box12112_3_gram1 : Tree 12 := .split 0 0x0 3 6 (-86279013831913) box12112_3_gram2 box12112_3_gram57
private theorem box12112_3_gram1_checked : box12112_3_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram1_run box12112_3_gram1_left_eq box12112_3_gram1_right_eq box12112_3_gram2_checked box12112_3_gram57_checked

def box12112_3_gram262 : Tree 12 := .split 2 0x61306032 2 8 (-157199288622897) box12112_3_gram263 box12112_3_gram280
private theorem box12112_3_gram262_checked : box12112_3_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram261_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram262_run box12112_3_gram262_left_eq box12112_3_gram262_right_eq box12112_3_gram263_checked box12112_3_gram280_checked

def box12112_3_gram309 : Tree 12 := .split 1 0x6130 2 8 (-157199288622897) box12112_3_gram310 box12112_3_gram319
private theorem box12112_3_gram309_checked : box12112_3_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram261_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram309_run box12112_3_gram309_left_eq box12112_3_gram309_right_eq box12112_3_gram310_checked box12112_3_gram319_checked

def box12112_3_gram261 : Tree 12 := .split 0 0x0 3 6 (59123870560233) box12112_3_gram262 box12112_3_gram309
private theorem box12112_3_gram261_checked : box12112_3_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram261_run box12112_3_gram261_left_eq box12112_3_gram261_right_eq box12112_3_gram262_checked box12112_3_gram309_checked

def box12112_3_gram260 : Tree 12 := .split 0 0x0 2 3 (77375014354418) box12112_3_gram261 box12112_3_gram336
private theorem box12112_3_gram260_checked : box12112_3_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram259_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram260_run box12112_3_gram260_left_eq box12112_3_gram260_right_eq box12112_3_gram261_checked box12112_3_gram336_checked

def box12112_3_gram259 : Tree 12 := .split 0 0x0 2 8 (-109871822293414) box12112_3_gram260 box12112_3_gram359
private theorem box12112_3_gram259_checked : box12112_3_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram258_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram259_run box12112_3_gram259_left_eq box12112_3_gram259_right_eq box12112_3_gram260_checked box12112_3_gram359_checked

def box12112_3_gram258 : Tree 12 := .split 0 0x0 3 6 (107591498690948) box12112_3_gram259 box12112_3_gram408
private theorem box12112_3_gram258_checked : box12112_3_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram258_run box12112_3_gram258_left_eq box12112_3_gram258_right_eq box12112_3_gram259_checked box12112_3_gram408_checked

def box12112_3_gram0 : Tree 12 := .split 3 0x3210b3874031 3 6 (10656242429518) box12112_3_gram1 box12112_3_gram258
private theorem box12112_3_gram0_checked : box12112_3_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_start = true :=
  Tree.checkToFrom_split_eq box12112_3_gram0_run box12112_3_gram0_left_eq box12112_3_gram0_right_eq box12112_3_gram1_checked box12112_3_gram258_checked

def box12112_3 : CoherenceTree 12 := .box box12112_3_gram0

theorem box12112_3_checked : box12112_3.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (204342036998912, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (204342036998912, 204526754952379)) (t := box12112_3_gram0)
    box12112_3_start_eq box12112_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
