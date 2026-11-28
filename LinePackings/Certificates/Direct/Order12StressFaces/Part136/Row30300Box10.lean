module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.box30300_10_gram130

/-! # Gram checks for row 30300 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_10_gram5 : Tree 12 := .split 1 0x5362 4 5 (91735910410352) box30300_10_gram6 box30300_10_gram15
private theorem box30300_10_gram5_checked : box30300_10_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram5_run box30300_10_gram5_left_eq box30300_10_gram5_right_eq box30300_10_gram6_checked box30300_10_gram15_checked

def box30300_10_gram50 : Tree 12 := .split 1 0xa654 5 6 (85943371418467) box30300_10_gram51 box30300_10_gram64
private theorem box30300_10_gram50_checked : box30300_10_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram50_run box30300_10_gram50_left_eq box30300_10_gram50_right_eq box30300_10_gram51_checked box30300_10_gram64_checked

def box30300_10_gram26 : Tree 12 := .split 0 0x0 4 5 (91735910410352) box30300_10_gram27 box30300_10_gram50
private theorem box30300_10_gram26_checked : box30300_10_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram26_run box30300_10_gram26_left_eq box30300_10_gram26_right_eq box30300_10_gram27_checked box30300_10_gram50_checked

def box30300_10_gram4 : Tree 12 := .split 3 0xb194b4659154 5 6 (65430820567061) box30300_10_gram5 box30300_10_gram26
private theorem box30300_10_gram4_checked : box30300_10_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram4_run box30300_10_gram4_left_eq box30300_10_gram4_right_eq box30300_10_gram5_checked box30300_10_gram26_checked

def box30300_10_gram2 : Tree 12 := .split 0 0x0 4 5 (69292513228318) box30300_10_gram3 box30300_10_gram4
private theorem box30300_10_gram2_checked : box30300_10_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram2_run box30300_10_gram2_left_eq box30300_10_gram2_right_eq box30300_10_gram3_checked box30300_10_gram4_checked

def box30300_10_gram1 : Tree 12 := .split 0 0x0 5 6 (106455922269873) box30300_10_gram2 box30300_10_gram81
private theorem box30300_10_gram1_checked : box30300_10_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram1_run box30300_10_gram1_left_eq box30300_10_gram1_right_eq box30300_10_gram2_checked box30300_10_gram81_checked

def box30300_10_gram102 : Tree 12 := .split 0 0x0 5 6 (51719403935300) box30300_10_gram103 box30300_10_gram114
private theorem box30300_10_gram102_checked : box30300_10_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram101_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram102_run box30300_10_gram102_left_eq box30300_10_gram102_right_eq box30300_10_gram103_checked box30300_10_gram114_checked

def box30300_10_gram101 : Tree 12 := .split 2 0x90415486 4 5 (141724926794713) box30300_10_gram102 box30300_10_gram127
private theorem box30300_10_gram101_checked : box30300_10_gram101.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram100_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram101_run box30300_10_gram101_left_eq box30300_10_gram101_right_eq box30300_10_gram102_checked box30300_10_gram127_checked

def box30300_10_gram100 : Tree 12 := .split 9 0x3140405153205486a2548254654250425041 5 6 (79033089006351) box30300_10_gram101 box30300_10_gram130
private theorem box30300_10_gram100_checked : box30300_10_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram100_run box30300_10_gram100_left_eq box30300_10_gram100_right_eq box30300_10_gram101_checked box30300_10_gram130_checked

def box30300_10_gram0 : Tree 12 := .split 6 0x603232606032326096b87263 4 5 (114179307592387) box30300_10_gram1 box30300_10_gram100
private theorem box30300_10_gram0_checked : box30300_10_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_start = true :=
  Tree.checkToFrom_split_eq box30300_10_gram0_run box30300_10_gram0_left_eq box30300_10_gram0_right_eq box30300_10_gram1_checked box30300_10_gram100_checked

def box30300_10 : CoherenceTree 12 := .box box30300_10_gram0

theorem box30300_10_checked : box30300_10.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30300_10_gram0)
    box30300_10_start_eq box30300_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
