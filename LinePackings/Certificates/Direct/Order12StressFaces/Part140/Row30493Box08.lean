module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.box30493_8_gram150

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_8_gram27 : Tree 12 := .split 4 0xb361b17571207032 3 5 (-91561698861648) box30493_8_gram28 box30493_8_gram57
private theorem box30493_8_gram27_checked : box30493_8_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram27_run box30493_8_gram27_left_eq box30493_8_gram27_right_eq box30493_8_gram28_checked box30493_8_gram57_checked

def box30493_8_gram80 : Tree 12 := .split 5 0x3120215398329532b361 3 5 (-91561698861648) box30493_8_gram81 box30493_8_gram90
private theorem box30493_8_gram80_checked : box30493_8_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram80_run box30493_8_gram80_left_eq box30493_8_gram80_right_eq box30493_8_gram81_checked box30493_8_gram90_checked

def box30493_8_gram26 : Tree 12 := .split 1 0x2153 2 3 (91561698861648) box30493_8_gram27 box30493_8_gram80
private theorem box30493_8_gram26_checked : box30493_8_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram26_run box30493_8_gram26_left_eq box30493_8_gram26_right_eq box30493_8_gram27_checked box30493_8_gram80_checked

def box30493_8_gram110 : Tree 12 := .split 2 0x90727032 3 5 (-45341255885944) box30493_8_gram111 box30493_8_gram124
private theorem box30493_8_gram110_checked : box30493_8_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram109_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram110_run box30493_8_gram110_left_eq box30493_8_gram110_right_eq box30493_8_gram111_checked box30493_8_gram124_checked

def box30493_8_gram129 : Tree 12 := .split 2 0x50737032 3 5 (-45341255885944) box30493_8_gram130 box30493_8_gram143
private theorem box30493_8_gram129_checked : box30493_8_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram109_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram129_run box30493_8_gram129_left_eq box30493_8_gram129_right_eq box30493_8_gram130_checked box30493_8_gram143_checked

def box30493_8_gram109 : Tree 12 := .split 0 0x0 2 3 (91561698861648) box30493_8_gram110 box30493_8_gram129
private theorem box30493_8_gram109_checked : box30493_8_gram109.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram109_run box30493_8_gram109_left_eq box30493_8_gram109_right_eq box30493_8_gram110_checked box30493_8_gram129_checked

def box30493_8_gram25 : Tree 12 := .split 0 0x0 3 5 (-68451477373796) box30493_8_gram26 box30493_8_gram109
private theorem box30493_8_gram25_checked : box30493_8_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram25_run box30493_8_gram25_left_eq box30493_8_gram25_right_eq box30493_8_gram26_checked box30493_8_gram109_checked

def box30493_8_gram15 : Tree 12 := .split 0 0x0 2 3 (68451477373796) box30493_8_gram16 box30493_8_gram25
private theorem box30493_8_gram15_checked : box30493_8_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram15_run box30493_8_gram15_left_eq box30493_8_gram15_right_eq box30493_8_gram16_checked box30493_8_gram25_checked

def box30493_8_gram1 : Tree 12 := .split 0 0x0 3 5 (-114671920349500) box30493_8_gram2 box30493_8_gram15
private theorem box30493_8_gram1_checked : box30493_8_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram1_run box30493_8_gram1_left_eq box30493_8_gram1_right_eq box30493_8_gram2_checked box30493_8_gram15_checked

def box30493_8_gram0 : Tree 12 := .split 2 0xb1655061 2 3 (114671920349500) box30493_8_gram1 box30493_8_gram150
private theorem box30493_8_gram0_checked : box30493_8_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_start = true :=
  Tree.checkToFrom_split_eq box30493_8_gram0_run box30493_8_gram0_left_eq box30493_8_gram0_right_eq box30493_8_gram1_checked box30493_8_gram150_checked

def box30493_8 : CoherenceTree 12 := .box box30493_8_gram0

theorem box30493_8_checked : box30493_8.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30493_8_gram0)
    box30493_8_start_eq box30493_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
