module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram65
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram163
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram215
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram249
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram255
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram280
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram308
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram341
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram356
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram405
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram427
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram487
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram548
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram593
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.box36653_12_gram622

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_12_gram1 : Tree 11 := .split 1 0x5320 0 8 (100388837219630) box36653_12_gram2 box36653_12_gram65
private theorem box36653_12_gram1_checked : box36653_12_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram1_run box36653_12_gram1_left_eq box36653_12_gram1_right_eq box36653_12_gram2_checked box36653_12_gram65_checked

def box36653_12_gram254 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram255 box36653_12_gram280
private theorem box36653_12_gram254_checked : box36653_12_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram248_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram254_run box36653_12_gram254_left_eq box36653_12_gram254_right_eq box36653_12_gram255_checked box36653_12_gram280_checked

def box36653_12_gram248 : Tree 11 := .split 0 0x0 5 8 (-150097408503961) box36653_12_gram249 box36653_12_gram254
private theorem box36653_12_gram248_checked : box36653_12_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram214_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram248_run box36653_12_gram248_left_eq box36653_12_gram248_right_eq box36653_12_gram249_checked box36653_12_gram254_checked

def box36653_12_gram214 : Tree 11 := .split 1 0x4051 0 8 (50680265935300) box36653_12_gram215 box36653_12_gram248
private theorem box36653_12_gram214_checked : box36653_12_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram162_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram214_run box36653_12_gram214_left_eq box36653_12_gram214_right_eq box36653_12_gram215_checked box36653_12_gram248_checked

def box36653_12_gram162 : Tree 11 := .split 0 0x0 0 5 (150097408503960) box36653_12_gram163 box36653_12_gram214
private theorem box36653_12_gram162_checked : box36653_12_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram162_run box36653_12_gram162_left_eq box36653_12_gram162_right_eq box36653_12_gram163_checked box36653_12_gram214_checked

def box36653_12_gram340 : Tree 11 := .split 0 0x0 0 8 (50680265935300) box36653_12_gram341 box36653_12_gram356
private theorem box36653_12_gram340_checked : box36653_12_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram339_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram340_run box36653_12_gram340_left_eq box36653_12_gram340_right_eq box36653_12_gram341_checked box36653_12_gram356_checked

def box36653_12_gram339 : Tree 11 := .split 1 0x4051 5 8 (-50680265935301) box36653_12_gram340 box36653_12_gram405
private theorem box36653_12_gram339_checked : box36653_12_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram307_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram339_run box36653_12_gram339_left_eq box36653_12_gram339_right_eq box36653_12_gram340_checked box36653_12_gram405_checked

def box36653_12_gram307 : Tree 11 := .split 0 0x0 0 5 (150097408503960) box36653_12_gram308 box36653_12_gram339
private theorem box36653_12_gram307_checked : box36653_12_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram307_run box36653_12_gram307_left_eq box36653_12_gram307_right_eq box36653_12_gram308_checked box36653_12_gram339_checked

def box36653_12_gram161 : Tree 11 := .split 0 0x0 5 8 (-100388837219631) box36653_12_gram162 box36653_12_gram307
private theorem box36653_12_gram161_checked : box36653_12_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram160_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram161_run box36653_12_gram161_left_eq box36653_12_gram161_right_eq box36653_12_gram162_checked box36653_12_gram307_checked

def box36653_12_gram547 : Tree 11 := .split 1 0x3180 5 8 (-50680265935301) box36653_12_gram548 box36653_12_gram593
private theorem box36653_12_gram547_checked : box36653_12_gram547.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram546_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram547_run box36653_12_gram547_left_eq box36653_12_gram547_right_eq box36653_12_gram548_checked box36653_12_gram593_checked

def box36653_12_gram546 : Tree 11 := .split 1 0x4051 0 8 (150097408503960) box36653_12_gram547 box36653_12_gram622
private theorem box36653_12_gram546_checked : box36653_12_gram546.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram486_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram546_run box36653_12_gram546_left_eq box36653_12_gram546_right_eq box36653_12_gram547_checked box36653_12_gram622_checked

def box36653_12_gram486 : Tree 11 := .split 0 0x0 0 5 (150097408503960) box36653_12_gram487 box36653_12_gram546
private theorem box36653_12_gram486_checked : box36653_12_gram486.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram426_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram486_run box36653_12_gram486_left_eq box36653_12_gram486_right_eq box36653_12_gram487_checked box36653_12_gram546_checked

def box36653_12_gram426 : Tree 11 := .split 0 0x0 5 8 (-100388837219631) box36653_12_gram427 box36653_12_gram486
private theorem box36653_12_gram426_checked : box36653_12_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram160_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram426_run box36653_12_gram426_left_eq box36653_12_gram426_right_eq box36653_12_gram427_checked box36653_12_gram486_checked

def box36653_12_gram160 : Tree 11 := .split 1 0x4051 0 8 (100388837219630) box36653_12_gram161 box36653_12_gram426
private theorem box36653_12_gram160_checked : box36653_12_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram160_run box36653_12_gram160_left_eq box36653_12_gram160_right_eq box36653_12_gram161_checked box36653_12_gram426_checked

def box36653_12_gram0 : Tree 11 := .split 3 0x603254a13260 0 5 (100388837219630) box36653_12_gram1 box36653_12_gram160
private theorem box36653_12_gram0_checked : box36653_12_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_start = true :=
  Tree.checkToFrom_split_eq box36653_12_gram0_run box36653_12_gram0_left_eq box36653_12_gram0_right_eq box36653_12_gram1_checked box36653_12_gram160_checked

def box36653_12 : CoherenceTree 11 := .box box36653_12_gram0

theorem box36653_12_checked : box36653_12.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (199376114722296, 199805979788291) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (199376114722296, 199805979788291)) (t := box36653_12_gram0)
    box36653_12_start_eq box36653_12_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
