module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram245
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram298
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram336
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram339
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram377
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram401
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram424
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram462
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram473
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram494
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram518
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram573
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.box12112_13_gram606

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_13_gram166 : Tree 12 := .split 1 0x2130 3 6 (-9263717389197) box12112_13_gram167 box12112_13_gram194
private theorem box12112_13_gram166_checked : box12112_13_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram165_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram166_run box12112_13_gram166_left_eq box12112_13_gram166_right_eq box12112_13_gram167_checked box12112_13_gram194_checked

def box12112_13_gram165 : Tree 12 := .split 0 0x0 2 3 (49146459321842) box12112_13_gram166 box12112_13_gram211
private theorem box12112_13_gram165_checked : box12112_13_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram165_run box12112_13_gram165_left_eq box12112_13_gram165_right_eq box12112_13_gram166_checked box12112_13_gram211_checked

def box12112_13_gram131 : Tree 12 := .split 1 0x6130 2 8 (-159931728949548) box12112_13_gram132 box12112_13_gram165
private theorem box12112_13_gram131_checked : box12112_13_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram131_run box12112_13_gram131_left_eq box12112_13_gram131_right_eq box12112_13_gram132_checked box12112_13_gram165_checked

def box12112_13_gram63 : Tree 12 := .split 1 0x6032 3 6 (-33223456486557) box12112_13_gram64 box12112_13_gram131
private theorem box12112_13_gram63_checked : box12112_13_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram63_run box12112_13_gram63_left_eq box12112_13_gram63_right_eq box12112_13_gram64_checked box12112_13_gram131_checked

def box12112_13_gram62 : Tree 12 := .split 1 0x3280 2 3 (77687806306622) box12112_13_gram63 box12112_13_gram242
private theorem box12112_13_gram62_checked : box12112_13_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram62_run box12112_13_gram62_left_eq box12112_13_gram62_right_eq box12112_13_gram63_checked box12112_13_gram242_checked

def box12112_13_gram297 : Tree 12 := .split 0 0x0 2 3 (53247655738402) box12112_13_gram298 box12112_13_gram303
private theorem box12112_13_gram297_checked : box12112_13_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram296_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram297_run box12112_13_gram297_left_eq box12112_13_gram297_right_eq box12112_13_gram298_checked box12112_13_gram303_checked

def box12112_13_gram296 : Tree 12 := .split 1 0x6130 2 8 (-67047317874558) box12112_13_gram297 box12112_13_gram336
private theorem box12112_13_gram296_checked : box12112_13_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram296_run box12112_13_gram296_left_eq box12112_13_gram296_right_eq box12112_13_gram297_checked box12112_13_gram336_checked

def box12112_13_gram244 : Tree 12 := .split 1 0x6032 3 6 (-33223456486557) box12112_13_gram245 box12112_13_gram296
private theorem box12112_13_gram244_checked : box12112_13_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram243_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram244_run box12112_13_gram244_left_eq box12112_13_gram244_right_eq box12112_13_gram245_checked box12112_13_gram296_checked

def box12112_13_gram243 : Tree 12 := .split 0 0x0 2 3 (85890199139742) box12112_13_gram244 box12112_13_gram339
private theorem box12112_13_gram243_checked : box12112_13_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram243_run box12112_13_gram243_left_eq box12112_13_gram243_right_eq box12112_13_gram244_checked box12112_13_gram339_checked

def box12112_13_gram61 : Tree 12 := .split 0 0x0 2 8 (-113489523412053) box12112_13_gram62 box12112_13_gram243
private theorem box12112_13_gram61_checked : box12112_13_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram61_run box12112_13_gram61_left_eq box12112_13_gram61_right_eq box12112_13_gram62_checked box12112_13_gram243_checked

def box12112_13_gram1 : Tree 12 := .split 0 0x0 3 6 (-81142934681277) box12112_13_gram2 box12112_13_gram61
private theorem box12112_13_gram1_checked : box12112_13_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram1_run box12112_13_gram1_left_eq box12112_13_gram1_right_eq box12112_13_gram2_checked box12112_13_gram61_checked

def box12112_13_gram400 : Tree 12 := .split 0 0x0 2 3 (49146459321842) box12112_13_gram401 box12112_13_gram424
private theorem box12112_13_gram400_checked : box12112_13_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram376_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram400_run box12112_13_gram400_left_eq box12112_13_gram400_right_eq box12112_13_gram401_checked box12112_13_gram424_checked

def box12112_13_gram376 : Tree 12 := .split 2 0x61306032 2 8 (-159931728949548) box12112_13_gram377 box12112_13_gram400
private theorem box12112_13_gram376_checked : box12112_13_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram376_run box12112_13_gram376_left_eq box12112_13_gram376_right_eq box12112_13_gram377_checked box12112_13_gram400_checked

def box12112_13_gram461 : Tree 12 := .split 1 0x6130 2 8 (-159931728949548) box12112_13_gram462 box12112_13_gram473
private theorem box12112_13_gram461_checked : box12112_13_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram461_run box12112_13_gram461_left_eq box12112_13_gram461_right_eq box12112_13_gram462_checked box12112_13_gram473_checked

def box12112_13_gram375 : Tree 12 := .split 0 0x0 3 6 (62615499902883) box12112_13_gram376 box12112_13_gram461
private theorem box12112_13_gram375_checked : box12112_13_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram374_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram375_run box12112_13_gram375_left_eq box12112_13_gram375_right_eq box12112_13_gram376_checked box12112_13_gram461_checked

def box12112_13_gram374 : Tree 12 := .split 1 0x3280 2 3 (77687806306622) box12112_13_gram375 box12112_13_gram494
private theorem box12112_13_gram374_checked : box12112_13_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram373_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram374_run box12112_13_gram374_left_eq box12112_13_gram374_right_eq box12112_13_gram375_checked box12112_13_gram494_checked

def box12112_13_gram517 : Tree 12 := .split 1 0x4285 2 3 (86058053316122) box12112_13_gram518 box12112_13_gram573
private theorem box12112_13_gram517_checked : box12112_13_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram373_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram517_run box12112_13_gram517_left_eq box12112_13_gram517_right_eq box12112_13_gram518_checked box12112_13_gram573_checked

def box12112_13_gram373 : Tree 12 := .split 0 0x0 2 8 (-113489523412053) box12112_13_gram374 box12112_13_gram517
private theorem box12112_13_gram373_checked : box12112_13_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram372_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram373_run box12112_13_gram373_left_eq box12112_13_gram373_right_eq box12112_13_gram374_checked box12112_13_gram517_checked

def box12112_13_gram372 : Tree 12 := .split 0 0x0 3 6 (110534978097603) box12112_13_gram373 box12112_13_gram606
private theorem box12112_13_gram372_checked : box12112_13_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram372_run box12112_13_gram372_left_eq box12112_13_gram372_right_eq box12112_13_gram373_checked box12112_13_gram606_checked

def box12112_13_gram0 : Tree 12 := .split 3 0xb38740316320 3 6 (14696021708163) box12112_13_gram1 box12112_13_gram372
private theorem box12112_13_gram0_checked : box12112_13_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_start = true :=
  Tree.checkToFrom_split_eq box12112_13_gram0_run box12112_13_gram0_left_eq box12112_13_gram0_right_eq box12112_13_gram1_checked box12112_13_gram372_checked

def box12112_13 : CoherenceTree 12 := .box box12112_13_gram0

theorem box12112_13_checked : box12112_13.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (206189216533576, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (206189216533576, 206373934487043)) (t := box12112_13_gram0)
    box12112_13_start_eq box12112_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
