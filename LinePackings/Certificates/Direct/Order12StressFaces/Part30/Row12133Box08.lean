module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram213
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.box12133_8_gram254

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_8_gram29 : Tree 12 := .split 0 0x0 1 8 (71693881273668) box12133_8_gram30 box12133_8_gram39
private theorem box12133_8_gram29_checked : box12133_8_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram29_run box12133_8_gram29_left_eq box12133_8_gram29_right_eq box12133_8_gram30_checked box12133_8_gram39_checked

def box12133_8_gram3 : Tree 12 := .split 1 0x4081 1 10 (68451477373796) box12133_8_gram4 box12133_8_gram29
private theorem box12133_8_gram3_checked : box12133_8_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram3_run box12133_8_gram3_left_eq box12133_8_gram3_right_eq box12133_8_gram4_checked box12133_8_gram29_checked

def box12133_8_gram2 : Tree 12 := .split 0 0x0 4 8 (99142224510928) box12133_8_gram3 box12133_8_gram76
private theorem box12133_8_gram2_checked : box12133_8_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram2_run box12133_8_gram2_left_eq box12133_8_gram2_right_eq box12133_8_gram3_checked box12133_8_gram76_checked

def box12133_8_gram80 : Tree 12 := .split 0 0x0 4 8 (60686629454510) box12133_8_gram81 box12133_8_gram116
private theorem box12133_8_gram80_checked : box12133_8_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram80_run box12133_8_gram80_left_eq box12133_8_gram80_right_eq box12133_8_gram81_checked box12133_8_gram116_checked

def box12133_8_gram79 : Tree 12 := .split 0 0x0 1 8 (161973164625161) box12133_8_gram80 box12133_8_gram129
private theorem box12133_8_gram79_checked : box12133_8_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram79_run box12133_8_gram79_left_eq box12133_8_gram79_right_eq box12133_8_gram80_checked box12133_8_gram129_checked

def box12133_8_gram160 : Tree 12 := .split 0 0x0 1 8 (161973164625161) box12133_8_gram161 box12133_8_gram198
private theorem box12133_8_gram160_checked : box12133_8_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram160_run box12133_8_gram160_left_eq box12133_8_gram160_right_eq box12133_8_gram161_checked box12133_8_gram198_checked

def box12133_8_gram78 : Tree 12 := .split 0 0x0 1 10 (68451477373796) box12133_8_gram79 box12133_8_gram160
private theorem box12133_8_gram78_checked : box12133_8_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram78_run box12133_8_gram78_left_eq box12133_8_gram78_right_eq box12133_8_gram79_checked box12133_8_gram160_checked

def box12133_8_gram77 : Tree 12 := .split 0 0x0 4 8 (99142224510928) box12133_8_gram78 box12133_8_gram213
private theorem box12133_8_gram77_checked : box12133_8_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram77_run box12133_8_gram77_left_eq box12133_8_gram77_right_eq box12133_8_gram78_checked box12133_8_gram213_checked

def box12133_8_gram1 : Tree 12 := .split 0 0x0 1 8 (116833522949415) box12133_8_gram2 box12133_8_gram77
private theorem box12133_8_gram1_checked : box12133_8_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram1_run box12133_8_gram1_left_eq box12133_8_gram1_right_eq box12133_8_gram2_checked box12133_8_gram77_checked

def box12133_8_gram214 : Tree 12 := .split 2 0x91a451a4 1 8 (116833522949415) box12133_8_gram215 box12133_8_gram254
private theorem box12133_8_gram214_checked : box12133_8_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram214_run box12133_8_gram214_left_eq box12133_8_gram214_right_eq box12133_8_gram215_checked box12133_8_gram254_checked

def box12133_8_gram0 : Tree 12 := .split 14 0x3210213032102130321021303210213032102130321084b9b083b173 1 10 (114671920349500) box12133_8_gram1 box12133_8_gram214
private theorem box12133_8_gram0_checked : box12133_8_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_start = true :=
  Tree.checkToFrom_split_eq box12133_8_gram0_run box12133_8_gram0_left_eq box12133_8_gram0_right_eq box12133_8_gram1_checked box12133_8_gram214_checked

def box12133_8 : CoherenceTree 12 := .box box12133_8_gram0

theorem box12133_8_checked : box12133_8.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12133_8_gram0)
    box12133_8_start_eq box12133_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
