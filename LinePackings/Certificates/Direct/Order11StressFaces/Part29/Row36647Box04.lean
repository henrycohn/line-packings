module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram5
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram34
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram43
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram85
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram121
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram150
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram181
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram211
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram232
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram253
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram270
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram289
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram315
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram366
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram393
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram416
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram431
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.box36647_4_gram446

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_4_gram4 : Tree 11 := .split 1 0x4251 4 6 (-145103347932144) box36647_4_gram5 box36647_4_gram34
private theorem box36647_4_gram4_checked : box36647_4_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram4_run box36647_4_gram4_left_eq box36647_4_gram4_right_eq box36647_4_gram5_checked box36647_4_gram34_checked

def box36647_4_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (42575925275774) box36647_4_gram4 box36647_4_gram43
private theorem box36647_4_gram3_checked : box36647_4_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram3_run box36647_4_gram3_left_eq box36647_4_gram3_right_eq box36647_4_gram4_checked box36647_4_gram43_checked

def box36647_4_gram120 : Tree 11 := .split 10 0x5062605250626052506260529276506276526052 5 6 (170735203596235) box36647_4_gram121 box36647_4_gram150
private theorem box36647_4_gram120_checked : box36647_4_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram84_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram120_run box36647_4_gram120_left_eq box36647_4_gram120_right_eq box36647_4_gram121_checked box36647_4_gram150_checked

def box36647_4_gram84 : Tree 11 := .split 2 0xa4968694 5 6 (145103347932143) box36647_4_gram85 box36647_4_gram120
private theorem box36647_4_gram84_checked : box36647_4_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram83_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram84_run box36647_4_gram84_left_eq box36647_4_gram84_right_eq box36647_4_gram85_checked box36647_4_gram120_checked

def box36647_4_gram83 : Tree 11 := .split 2 0x9154a451 4 6 (-145103347932144) box36647_4_gram84 box36647_4_gram181
private theorem box36647_4_gram83_checked : box36647_4_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram82_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram83_run box36647_4_gram83_left_eq box36647_4_gram83_right_eq box36647_4_gram84_checked box36647_4_gram181_checked

def box36647_4_gram210 : Tree 11 := .split 0 0x0 4 5 (68207780939866) box36647_4_gram211 box36647_4_gram232
private theorem box36647_4_gram210_checked : box36647_4_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram209_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram210_run box36647_4_gram210_left_eq box36647_4_gram210_right_eq box36647_4_gram211_checked box36647_4_gram232_checked

def box36647_4_gram209 : Tree 11 := .split 1 0xa496 5 6 (145103347932143) box36647_4_gram210 box36647_4_gram253
private theorem box36647_4_gram209_checked : box36647_4_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram208_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram209_run box36647_4_gram209_left_eq box36647_4_gram209_right_eq box36647_4_gram210_checked box36647_4_gram253_checked

def box36647_4_gram208 : Tree 11 := .split 0 0x0 4 6 (-145103347932144) box36647_4_gram209 box36647_4_gram270
private theorem box36647_4_gram208_checked : box36647_4_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram82_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram208_run box36647_4_gram208_left_eq box36647_4_gram208_right_eq box36647_4_gram209_checked box36647_4_gram270_checked

def box36647_4_gram82 : Tree 11 := .split 0 0x0 4 5 (42575925275774) box36647_4_gram83 box36647_4_gram208
private theorem box36647_4_gram82_checked : box36647_4_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram82_run box36647_4_gram82_left_eq box36647_4_gram82_right_eq box36647_4_gram83_checked box36647_4_gram208_checked

def box36647_4_gram2 : Tree 11 := .split 0 0x0 5 6 (93839636603959) box36647_4_gram3 box36647_4_gram82
private theorem box36647_4_gram2_checked : box36647_4_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram2_run box36647_4_gram2_left_eq box36647_4_gram2_right_eq box36647_4_gram3_checked box36647_4_gram82_checked

def box36647_4_gram1 : Tree 11 := .split 0 0x0 4 6 (-93839636603959) box36647_4_gram2 box36647_4_gram289
private theorem box36647_4_gram1_checked : box36647_4_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram1_run box36647_4_gram1_left_eq box36647_4_gram1_right_eq box36647_4_gram2_checked box36647_4_gram289_checked

def box36647_4_gram314 : Tree 11 := .split 0 0x0 4 5 (145103347932143) box36647_4_gram315 box36647_4_gram366
private theorem box36647_4_gram314_checked : box36647_4_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram313_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram314_run box36647_4_gram314_left_eq box36647_4_gram314_right_eq box36647_4_gram315_checked box36647_4_gram366_checked

def box36647_4_gram392 : Tree 11 := .split 0 0x0 4 6 (-145103347932144) box36647_4_gram393 box36647_4_gram416
private theorem box36647_4_gram392_checked : box36647_4_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram391_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram392_run box36647_4_gram392_left_eq box36647_4_gram392_right_eq box36647_4_gram393_checked box36647_4_gram416_checked

def box36647_4_gram391 : Tree 11 := .split 0 0x0 4 5 (145103347932143) box36647_4_gram392 box36647_4_gram431
private theorem box36647_4_gram391_checked : box36647_4_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram313_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram391_run box36647_4_gram391_left_eq box36647_4_gram391_right_eq box36647_4_gram392_checked box36647_4_gram431_checked

def box36647_4_gram313 : Tree 11 := .split 0 0x0 5 6 (93839636603959) box36647_4_gram314 box36647_4_gram391
private theorem box36647_4_gram313_checked : box36647_4_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram312_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram313_run box36647_4_gram313_left_eq box36647_4_gram313_right_eq box36647_4_gram314_checked box36647_4_gram391_checked

def box36647_4_gram312 : Tree 11 := .split 1 0xa451 4 6 (-93839636603959) box36647_4_gram313 box36647_4_gram446
private theorem box36647_4_gram312_checked : box36647_4_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram312_run box36647_4_gram312_left_eq box36647_4_gram312_right_eq box36647_4_gram313_checked box36647_4_gram446_checked

def box36647_4_gram0 : Tree 11 := .split 2 0x92763270 4 5 (93839636603959) box36647_4_gram1 box36647_4_gram312
private theorem box36647_4_gram0_checked : box36647_4_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_start = true :=
  Tree.checkToFrom_split_eq box36647_4_gram0_run box36647_4_gram0_left_eq box36647_4_gram0_right_eq box36647_4_gram1_checked box36647_4_gram312_checked

def box36647_4 : CoherenceTree 11 := .box box36647_4_gram0

theorem box36647_4_checked : box36647_4.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (195937194194333, 196367059260328) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (195937194194333, 196367059260328)) (t := box36647_4_gram0)
    box36647_4_start_eq box36647_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
