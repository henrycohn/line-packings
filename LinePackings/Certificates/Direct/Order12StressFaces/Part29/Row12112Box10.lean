module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram222
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram225
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram276
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram315
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram351
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram375
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram392
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram421
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram452
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram490
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram533
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.box12112_10_gram560

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_10_gram155 : Tree 12 := .split 0 0x0 2 3 (48298547019773) box12112_10_gram156 box12112_10_gram191
private theorem box12112_10_gram155_checked : box12112_10_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram155_run box12112_10_gram155_left_eq box12112_10_gram155_right_eq box12112_10_gram156_checked box12112_10_gram191_checked

def box12112_10_gram123 : Tree 12 := .split 1 0x6130 2 8 (-159110724029404) box12112_10_gram124 box12112_10_gram155
private theorem box12112_10_gram123_checked : box12112_10_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram123_run box12112_10_gram123_left_eq box12112_10_gram123_right_eq box12112_10_gram124_checked box12112_10_gram155_checked

def box12112_10_gram61 : Tree 12 := .split 1 0x6032 3 6 (-34613757986428) box12112_10_gram62 box12112_10_gram123
private theorem box12112_10_gram61_checked : box12112_10_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram61_run box12112_10_gram61_left_eq box12112_10_gram61_right_eq box12112_10_gram62_checked box12112_10_gram123_checked

def box12112_10_gram60 : Tree 12 := .split 1 0x3280 2 3 (77613539801861) box12112_10_gram61 box12112_10_gram222
private theorem box12112_10_gram60_checked : box12112_10_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram60_run box12112_10_gram60_left_eq box12112_10_gram60_right_eq box12112_10_gram61_checked box12112_10_gram222_checked

def box12112_10_gram224 : Tree 12 := .split 1 0x6032 3 6 (-34613757986428) box12112_10_gram225 box12112_10_gram276
private theorem box12112_10_gram224_checked : box12112_10_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram224_run box12112_10_gram224_left_eq box12112_10_gram224_right_eq box12112_10_gram225_checked box12112_10_gram276_checked

def box12112_10_gram223 : Tree 12 := .split 0 0x0 2 3 (84673849137638) box12112_10_gram224 box12112_10_gram315
private theorem box12112_10_gram223_checked : box12112_10_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram223_run box12112_10_gram223_left_eq box12112_10_gram223_right_eq box12112_10_gram224_checked box12112_10_gram315_checked

def box12112_10_gram59 : Tree 12 := .split 0 0x0 2 8 (-112401667432165) box12112_10_gram60 box12112_10_gram223
private theorem box12112_10_gram59_checked : box12112_10_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram59_run box12112_10_gram59_left_eq box12112_10_gram59_right_eq box12112_10_gram60_checked box12112_10_gram223_checked

def box12112_10_gram1 : Tree 12 := .split 0 0x0 3 6 (-82700465709042) box12112_10_gram2 box12112_10_gram59
private theorem box12112_10_gram1_checked : box12112_10_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram1_run box12112_10_gram1_left_eq box12112_10_gram1_right_eq box12112_10_gram2_checked box12112_10_gram59_checked

def box12112_10_gram374 : Tree 12 := .split 0 0x0 2 3 (48298547019773) box12112_10_gram375 box12112_10_gram392
private theorem box12112_10_gram374_checked : box12112_10_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram374_run box12112_10_gram374_left_eq box12112_10_gram374_right_eq box12112_10_gram375_checked box12112_10_gram392_checked

def box12112_10_gram350 : Tree 12 := .split 2 0x61306032 2 8 (-159110724029404) box12112_10_gram351 box12112_10_gram374
private theorem box12112_10_gram350_checked : box12112_10_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram350_run box12112_10_gram350_left_eq box12112_10_gram350_right_eq box12112_10_gram351_checked box12112_10_gram374_checked

def box12112_10_gram349 : Tree 12 := .split 0 0x0 3 6 (61559657458800) box12112_10_gram350 box12112_10_gram421
private theorem box12112_10_gram349_checked : box12112_10_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram348_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram349_run box12112_10_gram349_left_eq box12112_10_gram349_right_eq box12112_10_gram350_checked box12112_10_gram421_checked

def box12112_10_gram348 : Tree 12 := .split 1 0x3280 2 3 (77613539801861) box12112_10_gram349 box12112_10_gram452
private theorem box12112_10_gram348_checked : box12112_10_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram348_run box12112_10_gram348_left_eq box12112_10_gram348_right_eq box12112_10_gram349_checked box12112_10_gram452_checked

def box12112_10_gram489 : Tree 12 := .split 0 0x0 2 3 (84840976912342) box12112_10_gram490 box12112_10_gram533
private theorem box12112_10_gram489_checked : box12112_10_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram489_run box12112_10_gram489_left_eq box12112_10_gram489_right_eq box12112_10_gram490_checked box12112_10_gram533_checked

def box12112_10_gram347 : Tree 12 := .split 0 0x0 2 8 (-112401667432165) box12112_10_gram348 box12112_10_gram489
private theorem box12112_10_gram347_checked : box12112_10_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram347_run box12112_10_gram347_left_eq box12112_10_gram347_right_eq box12112_10_gram348_checked box12112_10_gram489_checked

def box12112_10_gram346 : Tree 12 := .split 0 0x0 3 6 (109646365181414) box12112_10_gram347 box12112_10_gram560
private theorem box12112_10_gram346_checked : box12112_10_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram346_run box12112_10_gram346_left_eq box12112_10_gram346_right_eq box12112_10_gram347_checked box12112_10_gram560_checked

def box12112_10_gram0 : Tree 12 := .split 2 0xb3874031 3 6 (13472949736186) box12112_10_gram1 box12112_10_gram346
private theorem box12112_10_gram0_checked : box12112_10_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_start = true :=
  Tree.checkToFrom_split_eq box12112_10_gram0_run box12112_10_gram0_left_eq box12112_10_gram0_right_eq box12112_10_gram1_checked box12112_10_gram346_checked

def box12112_10 : CoherenceTree 12 := .box box12112_10_gram0

theorem box12112_10_checked : box12112_10.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (205635062673177, 205819780626643) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 205819780626643)) (t := box12112_10_gram0)
    box12112_10_start_eq box12112_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
