module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram189
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.box19941_11_gram218

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_11_gram17 : Tree 12 := .split 0 0x0 3 11 (-136074157382388) box19941_11_gram18 box19941_11_gram43
private theorem box19941_11_gram17_checked : box19941_11_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram17_run box19941_11_gram17_left_eq box19941_11_gram17_right_eq box19941_11_gram18_checked box19941_11_gram43_checked

def box19941_11_gram16 : Tree 12 := .split 0 0x0 4 11 (66143816184664) box19941_11_gram17 box19941_11_gram68
private theorem box19941_11_gram16_checked : box19941_11_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram16_run box19941_11_gram16_left_eq box19941_11_gram16_right_eq box19941_11_gram17_checked box19941_11_gram68_checked

def box19941_11_gram4 : Tree 12 := .split 1 0xb731 3 11 (-159384271114962) box19941_11_gram5 box19941_11_gram16
private theorem box19941_11_gram4_checked : box19941_11_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram4_run box19941_11_gram4_left_eq box19941_11_gram4_right_eq box19941_11_gram5_checked box19941_11_gram16_checked

def box19941_11_gram86 : Tree 12 := .split 2 0x817387b3 1 11 (89453929917238) box19941_11_gram87 box19941_11_gram104
private theorem box19941_11_gram86_checked : box19941_11_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram84_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram86_run box19941_11_gram86_left_eq box19941_11_gram86_right_eq box19941_11_gram87_checked box19941_11_gram104_checked

def box19941_11_gram84 : Tree 12 := .split 0 0x0 3 11 (-139084910003713) box19941_11_gram85 box19941_11_gram86
private theorem box19941_11_gram84_checked : box19941_11_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram84_run box19941_11_gram84_left_eq box19941_11_gram84_right_eq box19941_11_gram85_checked box19941_11_gram86_checked

def box19941_11_gram83 : Tree 12 := .split 1 0xb731 4 11 (66143816184664) box19941_11_gram84 box19941_11_gram109
private theorem box19941_11_gram83_checked : box19941_11_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram83_run box19941_11_gram83_left_eq box19941_11_gram83_right_eq box19941_11_gram84_checked box19941_11_gram109_checked

def box19941_11_gram3 : Tree 12 := .split 0 0x0 1 11 (66143816184664) box19941_11_gram4 box19941_11_gram83
private theorem box19941_11_gram3_checked : box19941_11_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram3_run box19941_11_gram3_left_eq box19941_11_gram3_right_eq box19941_11_gram4_checked box19941_11_gram83_checked

def box19941_11_gram2 : Tree 12 := .split 1 0x93b8 4 11 (112764043649813) box19941_11_gram3 box19941_11_gram116
private theorem box19941_11_gram2_checked : box19941_11_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram2_run box19941_11_gram2_left_eq box19941_11_gram2_right_eq box19941_11_gram3_checked box19941_11_gram116_checked

def box19941_11_gram135 : Tree 12 := .split 1 0xb083 4 11 (112764043649813) box19941_11_gram136 box19941_11_gram189
private theorem box19941_11_gram135_checked : box19941_11_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram135_run box19941_11_gram135_left_eq box19941_11_gram135_right_eq box19941_11_gram136_checked box19941_11_gram189_checked

def box19941_11_gram1 : Tree 12 := .split 24 0x657163206120421072538230213032106153215321303210215321303210215360526032502121303210215321303210 3 11 (-112764043649813) box19941_11_gram2 box19941_11_gram135
private theorem box19941_11_gram1_checked : box19941_11_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram1_run box19941_11_gram1_left_eq box19941_11_gram1_right_eq box19941_11_gram2_checked box19941_11_gram135_checked

def box19941_11_gram0 : Tree 12 := .split 26 0x2153213032102153213032102153213032102153213032102153213032102153213032102153213032102153b652325175312130 1 11 (112764043649813) box19941_11_gram1 box19941_11_gram218
private theorem box19941_11_gram0_checked : box19941_11_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_start = true :=
  Tree.checkToFrom_split_eq box19941_11_gram0_run box19941_11_gram0_left_eq box19941_11_gram0_right_eq box19941_11_gram1_checked box19941_11_gram218_checked

def box19941_11 : CoherenceTree 12 := .box box19941_11_gram0

theorem box19941_11_checked : box19941_11.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (205819780626643, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (205819780626643, 206004498580110)) (t := box19941_11_gram0)
    box19941_11_start_eq box19941_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
