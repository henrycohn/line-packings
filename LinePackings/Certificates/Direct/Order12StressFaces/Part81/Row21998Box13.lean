module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.box21998_13_gram112

/-! # Gram checks for row 21998 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_13_gram51 : Tree 12 := .split 1 0x9180 2 8 (95386541092219) box21998_13_gram52 box21998_13_gram65
private theorem box21998_13_gram51_checked : box21998_13_gram51.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram51_run box21998_13_gram51_left_eq box21998_13_gram51_right_eq box21998_13_gram52_checked box21998_13_gram65_checked

def box21998_13_gram37 : Tree 12 := .split 0 0x0 0 8 (186800457873884) box21998_13_gram38 box21998_13_gram51
private theorem box21998_13_gram37_checked : box21998_13_gram37.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram37_run box21998_13_gram37_left_eq box21998_13_gram37_right_eq box21998_13_gram38_checked box21998_13_gram51_checked

def box21998_13_gram21 : Tree 12 := .split 2 0x71208230 2 8 (75025745887753) box21998_13_gram22 box21998_13_gram37
private theorem box21998_13_gram21_checked : box21998_13_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram21_run box21998_13_gram21_left_eq box21998_13_gram21_right_eq box21998_13_gram22_checked box21998_13_gram37_checked

def box21998_13_gram3 : Tree 12 := .split 0 0x0 0 8 (164640929912196) box21998_13_gram4 box21998_13_gram21
private theorem box21998_13_gram3_checked : box21998_13_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram3_run box21998_13_gram3_left_eq box21998_13_gram3_right_eq box21998_13_gram4_checked box21998_13_gram21_checked

def box21998_13_gram98 : Tree 12 := .split 10 0xb832869184914391409161909460913090838130 2 8 (126755466820980) box21998_13_gram99 box21998_13_gram104
private theorem box21998_13_gram98_checked : box21998_13_gram98.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram98_run box21998_13_gram98_left_eq box21998_13_gram98_right_eq box21998_13_gram99_checked box21998_13_gram104_checked

def box21998_13_gram88 : Tree 12 := .split 0 0x0 0 8 (197880221854728) box21998_13_gram89 box21998_13_gram98
private theorem box21998_13_gram88_checked : box21998_13_gram88.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram88_run box21998_13_gram88_left_eq box21998_13_gram88_right_eq box21998_13_gram89_checked box21998_13_gram98_checked

def box21998_13_gram87 : Tree 12 := .split 5 0x91309083918081308410 2 8 (137763597345275) box21998_13_gram88 box21998_13_gram109
private theorem box21998_13_gram87_checked : box21998_13_gram87.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram87_run box21998_13_gram87_left_eq box21998_13_gram87_right_eq box21998_13_gram88_checked box21998_13_gram109_checked

def box21998_13_gram81 : Tree 12 := .split 1 0x7120 0 8 (186800457873884) box21998_13_gram82 box21998_13_gram87
private theorem box21998_13_gram81_checked : box21998_13_gram81.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram81_run box21998_13_gram81_left_eq box21998_13_gram81_right_eq box21998_13_gram82_checked box21998_13_gram87_checked

def box21998_13_gram80 : Tree 12 := .split 0 0x0 2 8 (159779858393865) box21998_13_gram81 box21998_13_gram112
private theorem box21998_13_gram80_checked : box21998_13_gram80.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram80_run box21998_13_gram80_left_eq box21998_13_gram80_right_eq box21998_13_gram81_checked box21998_13_gram112_checked

def box21998_13_gram78 : Tree 12 := .split 0 0x0 0 8 (164640929912196) box21998_13_gram79 box21998_13_gram80
private theorem box21998_13_gram78_checked : box21998_13_gram78.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram78_run box21998_13_gram78_left_eq box21998_13_gram78_right_eq box21998_13_gram79_checked box21998_13_gram80_checked

def box21998_13_gram2 : Tree 12 := .split 2 0x5021b253 2 8 (115747336296686) box21998_13_gram3 box21998_13_gram78
private theorem box21998_13_gram2_checked : box21998_13_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_13_gram2_run box21998_13_gram2_left_eq box21998_13_gram2_right_eq box21998_13_gram3_checked box21998_13_gram78_checked

def box21998_13_gram0 : Tree 12 := .split 30 0x2153213032102153213032102153213032102153213032102130321021533210215321303210b275b7532153213032107398b0932153853121303210 0 8 (120321873988820) box21998_13_gram1 box21998_13_gram2
private theorem box21998_13_gram0_checked : box21998_13_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_start = true :=
  Tree.checkToFrom_split_eq box21998_13_gram0_run box21998_13_gram0_left_eq box21998_13_gram0_right_eq box21998_13_gram1_checked box21998_13_gram2_checked

def box21998_13 : CoherenceTree 12 := .box box21998_13_gram0

theorem box21998_13_checked : box21998_13.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21998_13_gram0)
    box21998_13_start_eq box21998_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
