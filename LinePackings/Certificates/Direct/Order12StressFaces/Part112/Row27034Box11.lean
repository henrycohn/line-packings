module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.box27034_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.box27034_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.box27034_11_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.box27034_11_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.box27034_11_gram236
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.box27034_11_gram315
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.box27034_11_gram383
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.box27034_11_gram450

/-! # Gram checks for row 27034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_11_gram5 : Tree 12 := .split 0 0x0 4 6 (-116858542213403) box27034_11_gram6 box27034_11_gram83
private theorem box27034_11_gram5_checked : box27034_11_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram5_run box27034_11_gram5_left_eq box27034_11_gram5_right_eq box27034_11_gram6_checked box27034_11_gram83_checked

def box27034_11_gram1 : Tree 12 := .split 0 0x0 0 11 (-72486012119635) box27034_11_gram2 box27034_11_gram5
private theorem box27034_11_gram1_checked : box27034_11_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram1_run box27034_11_gram1_left_eq box27034_11_gram1_right_eq box27034_11_gram2_checked box27034_11_gram5_checked

def box27034_11_gram235 : Tree 12 := .split 1 0x6120 4 6 (-116858542213403) box27034_11_gram236 box27034_11_gram315
private theorem box27034_11_gram235_checked : box27034_11_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram137_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram235_run box27034_11_gram235_left_eq box27034_11_gram235_right_eq box27034_11_gram236_checked box27034_11_gram315_checked

def box27034_11_gram137 : Tree 12 := .split 0 0x0 0 6 (116858542213402) box27034_11_gram138 box27034_11_gram235
private theorem box27034_11_gram137_checked : box27034_11_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram136_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram137_run box27034_11_gram137_left_eq box27034_11_gram137_right_eq box27034_11_gram138_checked box27034_11_gram235_checked

def box27034_11_gram382 : Tree 12 := .split 0 0x0 0 6 (116858542213402) box27034_11_gram383 box27034_11_gram450
private theorem box27034_11_gram382_checked : box27034_11_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram136_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram382_run box27034_11_gram382_left_eq box27034_11_gram382_right_eq box27034_11_gram383_checked box27034_11_gram450_checked

def box27034_11_gram136 : Tree 12 := .split 0 0x0 0 11 (114652071974593) box27034_11_gram137 box27034_11_gram382
private theorem box27034_11_gram136_checked : box27034_11_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram136_run box27034_11_gram136_left_eq box27034_11_gram136_right_eq box27034_11_gram137_checked box27034_11_gram382_checked

def box27034_11_gram0 : Tree 12 := .split 8 0x4210321021303210213032102130b051 0 11 (21083029927479) box27034_11_gram1 box27034_11_gram136
private theorem box27034_11_gram0_checked : box27034_11_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_start = true :=
  Tree.checkToFrom_split_eq box27034_11_gram0_run box27034_11_gram0_left_eq box27034_11_gram0_right_eq box27034_11_gram1_checked box27034_11_gram136_checked

def box27034_11 : CoherenceTree 12 := .box box27034_11_gram0

theorem box27034_11_checked : box27034_11.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27034_11_gram0)
    box27034_11_start_eq box27034_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
