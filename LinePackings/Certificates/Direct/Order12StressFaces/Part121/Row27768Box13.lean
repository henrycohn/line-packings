module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.box27768_13_gram104

/-! # Gram checks for row 27768 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_13_gram22 : Tree 12 := .split 1 0x3210 0 5 (98162346027132) box27768_13_gram23 box27768_13_gram34
private theorem box27768_13_gram22_checked : box27768_13_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram22_run box27768_13_gram22_left_eq box27768_13_gram22_right_eq box27768_13_gram23_checked box27768_13_gram34_checked

def box27768_13_gram10 : Tree 12 := .split 0 0x0 1 2 (59646916331018) box27768_13_gram11 box27768_13_gram22
private theorem box27768_13_gram10_checked : box27768_13_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram10_run box27768_13_gram10_left_eq box27768_13_gram10_right_eq box27768_13_gram11_checked box27768_13_gram22_checked

def box27768_13_gram2 : Tree 12 := .split 0 0x0 0 5 (76002818065444) box27768_13_gram3 box27768_13_gram10
private theorem box27768_13_gram2_checked : box27768_13_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram2_run box27768_13_gram2_left_eq box27768_13_gram2_right_eq box27768_13_gram3_checked box27768_13_gram10_checked

def box27768_13_gram1 : Tree 12 := .split 0 0x0 1 2 (91611540559708) box27768_13_gram2 box27768_13_gram47
private theorem box27768_13_gram1_checked : box27768_13_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram1_run box27768_13_gram1_left_eq box27768_13_gram1_right_eq box27768_13_gram2_checked box27768_13_gram47_checked

def box27768_13_gram66 : Tree 12 := .split 6 0xa08373a27642a32132505210 1 2 (43664604216673) box27768_13_gram67 box27768_13_gram74
private theorem box27768_13_gram66_checked : box27768_13_gram66.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram66_run box27768_13_gram66_left_eq box27768_13_gram66_right_eq box27768_13_gram67_checked box27768_13_gram74_checked

def box27768_13_gram65 : Tree 12 := .split 1 0xa271 0 5 (142481401950508) box27768_13_gram66 box27768_13_gram83
private theorem box27768_13_gram65_checked : box27768_13_gram65.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram65_run box27768_13_gram65_left_eq box27768_13_gram65_right_eq box27768_13_gram66_checked box27768_13_gram83_checked

def box27768_13_gram64 : Tree 12 := .split 2 0x43904051 1 2 (59646916331018) box27768_13_gram65 box27768_13_gram84
private theorem box27768_13_gram64_checked : box27768_13_gram64.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram64_run box27768_13_gram64_left_eq box27768_13_gram64_right_eq box27768_13_gram65_checked box27768_13_gram84_checked

def box27768_13_gram63 : Tree 12 := .split 0 0x0 0 5 (164640929912196) box27768_13_gram64 box27768_13_gram99
private theorem box27768_13_gram63_checked : box27768_13_gram63.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram63_run box27768_13_gram63_left_eq box27768_13_gram63_right_eq box27768_13_gram64_checked box27768_13_gram99_checked

def box27768_13_gram62 : Tree 12 := .split 0 0x0 1 2 (91611540559708) box27768_13_gram63 box27768_13_gram104
private theorem box27768_13_gram62_checked : box27768_13_gram62.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram62_run box27768_13_gram62_left_eq box27768_13_gram62_right_eq box27768_13_gram63_checked box27768_13_gram104_checked

def box27768_13_gram0 : Tree 12 := .split 4 0x2130b264926475a1 0 5 (120321873988820) box27768_13_gram1 box27768_13_gram62
private theorem box27768_13_gram0_checked : box27768_13_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_start = true :=
  Tree.checkToFrom_split_eq box27768_13_gram0_run box27768_13_gram0_left_eq box27768_13_gram0_right_eq box27768_13_gram1_checked box27768_13_gram62_checked

def box27768_13 : CoherenceTree 12 := .box box27768_13_gram0

theorem box27768_13_checked : box27768_13.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27768_13_gram0)
    box27768_13_start_eq box27768_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
