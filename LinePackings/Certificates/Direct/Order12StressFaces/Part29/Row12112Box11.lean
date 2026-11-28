module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram226
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram280
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram321
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram357
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram381
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram400
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram431
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram464
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram502
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram547
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.box12112_11_gram576

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_11_gram125 : Tree 12 := .split 3 0x728386322130 3 6 (-10136038120407) box12112_11_gram126 box12112_11_gram143
private theorem box12112_11_gram125_checked : box12112_11_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram125_run box12112_11_gram125_left_eq box12112_11_gram125_right_eq box12112_11_gram126_checked box12112_11_gram143_checked

def box12112_11_gram124 : Tree 12 := .split 0 0x0 2 3 (47795320204573) box12112_11_gram125 box12112_11_gram154
private theorem box12112_11_gram124_checked : box12112_11_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram124_run box12112_11_gram124_left_eq box12112_11_gram124_right_eq box12112_11_gram125_checked box12112_11_gram154_checked

def box12112_11_gram155 : Tree 12 := .split 0 0x0 2 3 (48581940485434) box12112_11_gram156 box12112_11_gram195
private theorem box12112_11_gram155_checked : box12112_11_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram155_run box12112_11_gram155_left_eq box12112_11_gram155_right_eq box12112_11_gram156_checked box12112_11_gram195_checked

def box12112_11_gram123 : Tree 12 := .split 1 0x6130 2 8 (-159384271114962) box12112_11_gram124 box12112_11_gram155
private theorem box12112_11_gram123_checked : box12112_11_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram123_run box12112_11_gram123_left_eq box12112_11_gram123_right_eq box12112_11_gram124_checked box12112_11_gram155_checked

def box12112_11_gram61 : Tree 12 := .split 1 0x6032 3 6 (-34151653309353) box12112_11_gram62 box12112_11_gram123
private theorem box12112_11_gram61_checked : box12112_11_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram61_run box12112_11_gram61_left_eq box12112_11_gram61_right_eq box12112_11_gram62_checked box12112_11_gram123_checked

def box12112_11_gram60 : Tree 12 := .split 1 0x3280 2 3 (77640292251352) box12112_11_gram61 box12112_11_gram226
private theorem box12112_11_gram60_checked : box12112_11_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram60_run box12112_11_gram60_left_eq box12112_11_gram60_right_eq box12112_11_gram61_checked box12112_11_gram226_checked

def box12112_11_gram228 : Tree 12 := .split 1 0x6032 3 6 (-34151653309353) box12112_11_gram229 box12112_11_gram280
private theorem box12112_11_gram228_checked : box12112_11_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram228_run box12112_11_gram228_left_eq box12112_11_gram228_right_eq box12112_11_gram229_checked box12112_11_gram280_checked

def box12112_11_gram227 : Tree 12 := .split 0 0x0 2 3 (85078935475545) box12112_11_gram228 box12112_11_gram321
private theorem box12112_11_gram227_checked : box12112_11_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram227_run box12112_11_gram227_left_eq box12112_11_gram227_right_eq box12112_11_gram228_checked box12112_11_gram321_checked

def box12112_11_gram59 : Tree 12 := .split 0 0x0 2 8 (-112764043649813) box12112_11_gram60 box12112_11_gram227
private theorem box12112_11_gram59_checked : box12112_11_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram59_run box12112_11_gram59_left_eq box12112_11_gram59_right_eq box12112_11_gram60_checked box12112_11_gram227_checked

def box12112_11_gram1 : Tree 12 := .split 0 0x0 3 6 (-82182883687245) box12112_11_gram2 box12112_11_gram59
private theorem box12112_11_gram1_checked : box12112_11_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram1_run box12112_11_gram1_left_eq box12112_11_gram1_right_eq box12112_11_gram2_checked box12112_11_gram59_checked

def box12112_11_gram380 : Tree 12 := .split 0 0x0 2 3 (48581940485434) box12112_11_gram381 box12112_11_gram400
private theorem box12112_11_gram380_checked : box12112_11_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram356_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram380_run box12112_11_gram380_left_eq box12112_11_gram380_right_eq box12112_11_gram381_checked box12112_11_gram400_checked

def box12112_11_gram356 : Tree 12 := .split 2 0x61306032 2 8 (-159384271114962) box12112_11_gram357 box12112_11_gram380
private theorem box12112_11_gram356_checked : box12112_11_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram355_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram356_run box12112_11_gram356_left_eq box12112_11_gram356_right_eq box12112_11_gram357_checked box12112_11_gram380_checked

def box12112_11_gram355 : Tree 12 := .split 0 0x0 3 6 (61910807446432) box12112_11_gram356 box12112_11_gram431
private theorem box12112_11_gram355_checked : box12112_11_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram354_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram355_run box12112_11_gram355_left_eq box12112_11_gram355_right_eq box12112_11_gram356_checked box12112_11_gram431_checked

def box12112_11_gram354 : Tree 12 := .split 1 0x3280 2 3 (77640292251352) box12112_11_gram355 box12112_11_gram464
private theorem box12112_11_gram354_checked : box12112_11_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram353_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram354_run box12112_11_gram354_left_eq box12112_11_gram354_right_eq box12112_11_gram355_checked box12112_11_gram464_checked

def box12112_11_gram501 : Tree 12 := .split 0 0x0 2 3 (85246305202613) box12112_11_gram502 box12112_11_gram547
private theorem box12112_11_gram501_checked : box12112_11_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram501_run box12112_11_gram501_left_eq box12112_11_gram501_right_eq box12112_11_gram502_checked box12112_11_gram547_checked

def box12112_11_gram353 : Tree 12 := .split 0 0x0 2 8 (-112764043649813) box12112_11_gram354 box12112_11_gram501
private theorem box12112_11_gram353_checked : box12112_11_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram353_run box12112_11_gram353_left_eq box12112_11_gram353_right_eq box12112_11_gram354_checked box12112_11_gram501_checked

def box12112_11_gram352 : Tree 12 := .split 0 0x0 3 6 (109942037824325) box12112_11_gram353 box12112_11_gram576
private theorem box12112_11_gram352_checked : box12112_11_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram352_run box12112_11_gram352_left_eq box12112_11_gram352_right_eq box12112_11_gram353_checked box12112_11_gram576_checked

def box12112_11_gram0 : Tree 12 := .split 2 0xb3874031 3 6 (13879577068540) box12112_11_gram1 box12112_11_gram352
private theorem box12112_11_gram0_checked : box12112_11_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_start = true :=
  Tree.checkToFrom_split_eq box12112_11_gram0_run box12112_11_gram0_left_eq box12112_11_gram0_right_eq box12112_11_gram1_checked box12112_11_gram352_checked

def box12112_11 : CoherenceTree 12 := .box box12112_11_gram0

theorem box12112_11_checked : box12112_11.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (205819780626643, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (205819780626643, 206004498580110)) (t := box12112_11_gram0)
    box12112_11_start_eq box12112_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
