module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram223
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram239
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram250
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram259
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram284
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram300
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram313
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram328
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram329
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.box30328_11_gram344

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_11_gram45 : Tree 12 := .split 2 0xa0737230 5 7 (-117402820266668) box30328_11_gram46 box30328_11_gram85
private theorem box30328_11_gram45_checked : box30328_11_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram45_run box30328_11_gram45_left_eq box30328_11_gram45_right_eq box30328_11_gram46_checked box30328_11_gram85_checked

def box30328_11_gram1 : Tree 12 := .split 2 0xa052b051 0 7 (112764043649813) box30328_11_gram2 box30328_11_gram45
private theorem box30328_11_gram1_checked : box30328_11_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram1_run box30328_11_gram1_left_eq box30328_11_gram1_right_eq box30328_11_gram2_checked box30328_11_gram45_checked

def box30328_11_gram108 : Tree 12 := .split 2 0xa1b5ba75 0 7 (89453929917238) box30328_11_gram109 box30328_11_gram118
private theorem box30328_11_gram108_checked : box30328_11_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram107_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram108_run box30328_11_gram108_left_eq box30328_11_gram108_right_eq box30328_11_gram109_checked box30328_11_gram118_checked

def box30328_11_gram107 : Tree 12 := .split 0 0x0 5 7 (-161703659423389) box30328_11_gram108 box30328_11_gram143
private theorem box30328_11_gram107_checked : box30328_11_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram107_run box30328_11_gram107_left_eq box30328_11_gram107_right_eq box30328_11_gram108_checked box30328_11_gram143_checked

def box30328_11_gram95 : Tree 12 := .split 1 0x2150 0 7 (66143816184664) box30328_11_gram96 box30328_11_gram107
private theorem box30328_11_gram95_checked : box30328_11_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram95_run box30328_11_gram95_left_eq box30328_11_gram95_right_eq box30328_11_gram96_checked box30328_11_gram107_checked

def box30328_11_gram165 : Tree 12 := .split 0 0x0 5 7 (-161703659423389) box30328_11_gram166 box30328_11_gram181
private theorem box30328_11_gram165_checked : box30328_11_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram164_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram165_run box30328_11_gram165_left_eq box30328_11_gram165_right_eq box30328_11_gram166_checked box30328_11_gram181_checked

def box30328_11_gram238 : Tree 12 := .split 2 0xb2512150 0 7 (89453929917238) box30328_11_gram239 box30328_11_gram250
private theorem box30328_11_gram238_checked : box30328_11_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram222_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram238_run box30328_11_gram238_left_eq box30328_11_gram238_right_eq box30328_11_gram239_checked box30328_11_gram250_checked

def box30328_11_gram222 : Tree 12 := .split 0 0x0 0 5 (182694384847535) box30328_11_gram223 box30328_11_gram238
private theorem box30328_11_gram222_checked : box30328_11_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram222_run box30328_11_gram222_left_eq box30328_11_gram222_right_eq box30328_11_gram223_checked box30328_11_gram238_checked

def box30328_11_gram198 : Tree 12 := .split 1 0xa073 5 7 (-161703659423389) box30328_11_gram199 box30328_11_gram222
private theorem box30328_11_gram198_checked : box30328_11_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram164_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram198_run box30328_11_gram198_left_eq box30328_11_gram198_right_eq box30328_11_gram199_checked box30328_11_gram222_checked

def box30328_11_gram164 : Tree 12 := .split 0 0x0 0 7 (66143816184664) box30328_11_gram165 box30328_11_gram198
private theorem box30328_11_gram164_checked : box30328_11_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram94_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram164_run box30328_11_gram164_left_eq box30328_11_gram164_right_eq box30328_11_gram165_checked box30328_11_gram198_checked

def box30328_11_gram94 : Tree 12 := .split 0 0x0 0 5 (159384271114961) box30328_11_gram95 box30328_11_gram164
private theorem box30328_11_gram94_checked : box30328_11_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram94_run box30328_11_gram94_left_eq box30328_11_gram94_right_eq box30328_11_gram95_checked box30328_11_gram164_checked

def box30328_11_gram93 : Tree 12 := .split 0 0x0 5 7 (-117402820266668) box30328_11_gram94 box30328_11_gram259
private theorem box30328_11_gram93_checked : box30328_11_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram93_run box30328_11_gram93_left_eq box30328_11_gram93_right_eq box30328_11_gram94_checked box30328_11_gram259_checked

def box30328_11_gram299 : Tree 12 := .split 0 0x0 0 5 (136074157382387) box30328_11_gram300 box30328_11_gram313
private theorem box30328_11_gram299_checked : box30328_11_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram283_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram299_run box30328_11_gram299_left_eq box30328_11_gram299_right_eq box30328_11_gram300_checked box30328_11_gram313_checked

def box30328_11_gram283 : Tree 12 := .split 1 0x8073 5 7 (-161703659423389) box30328_11_gram284 box30328_11_gram299
private theorem box30328_11_gram283_checked : box30328_11_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram282_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram283_run box30328_11_gram283_left_eq box30328_11_gram283_right_eq box30328_11_gram284_checked box30328_11_gram299_checked

def box30328_11_gram282 : Tree 12 := .split 0 0x0 0 7 (159384271114961) box30328_11_gram283 box30328_11_gram328
private theorem box30328_11_gram282_checked : box30328_11_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram281_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram282_run box30328_11_gram282_left_eq box30328_11_gram282_right_eq box30328_11_gram283_checked box30328_11_gram328_checked

def box30328_11_gram281 : Tree 12 := .split 1 0x72a5 0 5 (159384271114961) box30328_11_gram282 box30328_11_gram329
private theorem box30328_11_gram281_checked : box30328_11_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram280_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram281_run box30328_11_gram281_left_eq box30328_11_gram281_right_eq box30328_11_gram282_checked box30328_11_gram329_checked

def box30328_11_gram280 : Tree 12 := .split 2 0xa0737230 5 7 (-117402820266668) box30328_11_gram281 box30328_11_gram344
private theorem box30328_11_gram280_checked : box30328_11_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram280_run box30328_11_gram280_left_eq box30328_11_gram280_right_eq box30328_11_gram281_checked box30328_11_gram344_checked

def box30328_11_gram92 : Tree 12 := .split 1 0xa052 0 7 (112764043649813) box30328_11_gram93 box30328_11_gram280
private theorem box30328_11_gram92_checked : box30328_11_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram92_run box30328_11_gram92_left_eq box30328_11_gram92_right_eq box30328_11_gram93_checked box30328_11_gram280_checked

def box30328_11_gram0 : Tree 12 := .split 0 0x0 0 5 (112764043649813) box30328_11_gram1 box30328_11_gram92
private theorem box30328_11_gram0_checked : box30328_11_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_start = true :=
  Tree.checkToFrom_split_eq box30328_11_gram0_run box30328_11_gram0_left_eq box30328_11_gram0_right_eq box30328_11_gram1_checked box30328_11_gram92_checked

def box30328_11 : CoherenceTree 12 := .box box30328_11_gram0

theorem box30328_11_checked : box30328_11.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (205819780626643, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (205819780626643, 206004498580110)) (t := box30328_11_gram0)
    box30328_11_start_eq box30328_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
