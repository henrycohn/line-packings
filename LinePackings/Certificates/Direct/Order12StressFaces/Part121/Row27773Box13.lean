module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.box27773_13_gram100

/-! # Gram checks for row 27773 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_13_gram22 : Tree 12 := .split 3 0x637276423210 0 5 (98162346027132) box27773_13_gram23 box27773_13_gram34
private theorem box27773_13_gram22_checked : box27773_13_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram22_run box27773_13_gram22_left_eq box27773_13_gram22_right_eq box27773_13_gram23_checked box27773_13_gram34_checked

def box27773_13_gram10 : Tree 12 := .split 0 0x0 1 2 (59646916331018) box27773_13_gram11 box27773_13_gram22
private theorem box27773_13_gram10_checked : box27773_13_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram10_run box27773_13_gram10_left_eq box27773_13_gram10_right_eq box27773_13_gram11_checked box27773_13_gram22_checked

def box27773_13_gram2 : Tree 12 := .split 0 0x0 0 5 (76002818065444) box27773_13_gram3 box27773_13_gram10
private theorem box27773_13_gram2_checked : box27773_13_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram2_run box27773_13_gram2_left_eq box27773_13_gram2_right_eq box27773_13_gram3_checked box27773_13_gram10_checked

def box27773_13_gram1 : Tree 12 := .split 0 0x0 1 2 (91611540559708) box27773_13_gram2 box27773_13_gram47
private theorem box27773_13_gram1_checked : box27773_13_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram1_run box27773_13_gram1_left_eq box27773_13_gram1_right_eq box27773_13_gram2_checked box27773_13_gram47_checked

def box27773_13_gram62 : Tree 12 := .split 1 0x4051 1 2 (59646916331018) box27773_13_gram63 box27773_13_gram78
private theorem box27773_13_gram62_checked : box27773_13_gram62.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram62_run box27773_13_gram62_left_eq box27773_13_gram62_right_eq box27773_13_gram63_checked box27773_13_gram78_checked

def box27773_13_gram61 : Tree 12 := .split 0 0x0 0 5 (164640929912196) box27773_13_gram62 box27773_13_gram95
private theorem box27773_13_gram61_checked : box27773_13_gram61.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram61_run box27773_13_gram61_left_eq box27773_13_gram61_right_eq box27773_13_gram62_checked box27773_13_gram95_checked

def box27773_13_gram60 : Tree 12 := .split 0 0x0 1 2 (91611540559708) box27773_13_gram61 box27773_13_gram100
private theorem box27773_13_gram60_checked : box27773_13_gram60.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram60_run box27773_13_gram60_left_eq box27773_13_gram60_right_eq box27773_13_gram61_checked box27773_13_gram100_checked

def box27773_13_gram0 : Tree 12 := .split 4 0xa6b4b2649264a781 0 5 (120321873988820) box27773_13_gram1 box27773_13_gram60
private theorem box27773_13_gram0_checked : box27773_13_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_start = true :=
  Tree.checkToFrom_split_eq box27773_13_gram0_run box27773_13_gram0_left_eq box27773_13_gram0_right_eq box27773_13_gram1_checked box27773_13_gram60_checked

def box27773_13 : CoherenceTree 12 := .box box27773_13_gram0

theorem box27773_13_checked : box27773_13.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27773_13_gram0)
    box27773_13_start_eq box27773_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
