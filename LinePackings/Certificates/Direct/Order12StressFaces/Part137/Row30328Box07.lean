module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram213
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram234
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram250
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram261
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram272
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram273
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.box30328_7_gram292

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_7_gram1 : Tree 12 := .split 3 0xa052b0512150 0 7 (111315993433102) box30328_7_gram2 box30328_7_gram45
private theorem box30328_7_gram1_checked : box30328_7_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram1_run box30328_7_gram1_left_eq box30328_7_gram1_right_eq box30328_7_gram2_checked box30328_7_gram45_checked

def box30328_7_gram92 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (134803401766387) box30328_7_gram93 box30328_7_gram102
private theorem box30328_7_gram92_checked : box30328_7_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram92_run box30328_7_gram92_left_eq box30328_7_gram92_right_eq box30328_7_gram93_checked box30328_7_gram102_checked

def box30328_7_gram91 : Tree 12 := .split 0 0x0 5 7 (-160155246073441) box30328_7_gram92 box30328_7_gram115
private theorem box30328_7_gram91_checked : box30328_7_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram83_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram91_run box30328_7_gram91_left_eq box30328_7_gram91_right_eq box30328_7_gram92_checked box30328_7_gram115_checked

def box30328_7_gram83 : Tree 12 := .split 1 0x2150 0 7 (64341176766531) box30328_7_gram84 box30328_7_gram91
private theorem box30328_7_gram83_checked : box30328_7_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram83_run box30328_7_gram83_left_eq box30328_7_gram83_right_eq box30328_7_gram84_checked box30328_7_gram91_checked

def box30328_7_gram178 : Tree 12 := .split 0 0x0 0 5 (181778218432959) box30328_7_gram179 box30328_7_gram198
private theorem box30328_7_gram178_checked : box30328_7_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram178_run box30328_7_gram178_left_eq box30328_7_gram178_right_eq box30328_7_gram179_checked box30328_7_gram198_checked

def box30328_7_gram158 : Tree 12 := .split 1 0xa073 5 7 (-160155246073441) box30328_7_gram159 box30328_7_gram178
private theorem box30328_7_gram158_checked : box30328_7_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram158_run box30328_7_gram158_left_eq box30328_7_gram158_right_eq box30328_7_gram159_checked box30328_7_gram178_checked

def box30328_7_gram134 : Tree 12 := .split 0 0x0 0 7 (64341176766531) box30328_7_gram135 box30328_7_gram158
private theorem box30328_7_gram134_checked : box30328_7_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram134_run box30328_7_gram134_left_eq box30328_7_gram134_right_eq box30328_7_gram135_checked box30328_7_gram158_checked

def box30328_7_gram82 : Tree 12 := .split 0 0x0 0 5 (158290810099673) box30328_7_gram83 box30328_7_gram134
private theorem box30328_7_gram82_checked : box30328_7_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram82_run box30328_7_gram82_left_eq box30328_7_gram82_right_eq box30328_7_gram83_checked box30328_7_gram134_checked

def box30328_7_gram81 : Tree 12 := .split 0 0x0 5 7 (-115044865380636) box30328_7_gram82 box30328_7_gram213
private theorem box30328_7_gram81_checked : box30328_7_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram81_run box30328_7_gram81_left_eq box30328_7_gram81_right_eq box30328_7_gram82_checked box30328_7_gram213_checked

def box30328_7_gram249 : Tree 12 := .split 0 0x0 0 5 (134803401766387) box30328_7_gram250 box30328_7_gram261
private theorem box30328_7_gram249_checked : box30328_7_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram233_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram249_run box30328_7_gram249_left_eq box30328_7_gram249_right_eq box30328_7_gram250_checked box30328_7_gram261_checked

def box30328_7_gram233 : Tree 12 := .split 1 0x8073 5 7 (-160155246073441) box30328_7_gram234 box30328_7_gram249
private theorem box30328_7_gram233_checked : box30328_7_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram233_run box30328_7_gram233_left_eq box30328_7_gram233_right_eq box30328_7_gram234_checked box30328_7_gram249_checked

def box30328_7_gram232 : Tree 12 := .split 0 0x0 0 7 (158290810099673) box30328_7_gram233 box30328_7_gram272
private theorem box30328_7_gram232_checked : box30328_7_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram232_run box30328_7_gram232_left_eq box30328_7_gram232_right_eq box30328_7_gram233_checked box30328_7_gram272_checked

def box30328_7_gram231 : Tree 12 := .split 1 0x72a5 0 5 (158290810099673) box30328_7_gram232 box30328_7_gram273
private theorem box30328_7_gram231_checked : box30328_7_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram230_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram231_run box30328_7_gram231_left_eq box30328_7_gram231_right_eq box30328_7_gram232_checked box30328_7_gram273_checked

def box30328_7_gram230 : Tree 12 := .split 2 0xa0737230 5 7 (-115044865380636) box30328_7_gram231 box30328_7_gram292
private theorem box30328_7_gram230_checked : box30328_7_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram230_run box30328_7_gram230_left_eq box30328_7_gram230_right_eq box30328_7_gram231_checked box30328_7_gram292_checked

def box30328_7_gram80 : Tree 12 := .split 0 0x0 0 7 (111315993433102) box30328_7_gram81 box30328_7_gram230
private theorem box30328_7_gram80_checked : box30328_7_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram80_run box30328_7_gram80_left_eq box30328_7_gram80_right_eq box30328_7_gram81_checked box30328_7_gram230_checked

def box30328_7_gram0 : Tree 12 := .split 0 0x0 0 5 (111315993433102) box30328_7_gram1 box30328_7_gram80
private theorem box30328_7_gram0_checked : box30328_7_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_start = true :=
  Tree.checkToFrom_split_eq box30328_7_gram0_run box30328_7_gram0_left_eq box30328_7_gram0_right_eq box30328_7_gram1_checked box30328_7_gram80_checked

def box30328_7 : CoherenceTree 12 := .box box30328_7_gram0

theorem box30328_7_checked : box30328_7.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (205080908812778, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (205080908812778, 205265626766245)) (t := box30328_7_gram0)
    box30328_7_start_eq box30328_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
