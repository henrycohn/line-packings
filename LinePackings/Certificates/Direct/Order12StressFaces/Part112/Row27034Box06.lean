module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.box27034_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.box27034_6_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.box27034_6_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.box27034_6_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.box27034_6_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.box27034_6_gram285
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.box27034_6_gram345
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.box27034_6_gram418

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_6_gram5 : Tree 12 := .split 0 0x0 4 6 (-113219021286511) box27034_6_gram6 box27034_6_gram73
private theorem box27034_6_gram5_checked : box27034_6_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram5_run box27034_6_gram5_left_eq box27034_6_gram5_right_eq box27034_6_gram6_checked box27034_6_gram73_checked

def box27034_6_gram1 : Tree 12 := .split 0 0x0 0 11 (-77433485665107) box27034_6_gram2 box27034_6_gram5
private theorem box27034_6_gram1_checked : box27034_6_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram1_run box27034_6_gram1_left_eq box27034_6_gram1_right_eq box27034_6_gram2_checked box27034_6_gram5_checked

def box27034_6_gram209 : Tree 12 := .split 1 0x6120 4 6 (-113219021286511) box27034_6_gram210 box27034_6_gram285
private theorem box27034_6_gram209_checked : box27034_6_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram115_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram209_run box27034_6_gram209_left_eq box27034_6_gram209_right_eq box27034_6_gram210_checked box27034_6_gram285_checked

def box27034_6_gram115 : Tree 12 := .split 0 0x0 0 6 (113219021286510) box27034_6_gram116 box27034_6_gram209
private theorem box27034_6_gram115_checked : box27034_6_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram114_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram115_run box27034_6_gram115_left_eq box27034_6_gram115_right_eq box27034_6_gram116_checked box27034_6_gram209_checked

def box27034_6_gram344 : Tree 12 := .split 0 0x0 0 6 (113219021286510) box27034_6_gram345 box27034_6_gram418
private theorem box27034_6_gram344_checked : box27034_6_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram344_run box27034_6_gram344_left_eq box27034_6_gram344_right_eq box27034_6_gram345_checked box27034_6_gram418_checked

def box27034_6_gram114 : Tree 12 := .split 0 0x0 0 11 (111771461102993) box27034_6_gram115 box27034_6_gram344
private theorem box27034_6_gram114_checked : box27034_6_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram114_run box27034_6_gram114_left_eq box27034_6_gram114_right_eq box27034_6_gram115_checked box27034_6_gram344_checked

def box27034_6_gram0 : Tree 12 := .split 7 0x321042302130321021303210b051 0 11 (17168987718943) box27034_6_gram1 box27034_6_gram114
private theorem box27034_6_gram0_checked : box27034_6_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_start = true :=
  Tree.checkToFrom_split_eq box27034_6_gram0_run box27034_6_gram0_left_eq box27034_6_gram0_right_eq box27034_6_gram1_checked box27034_6_gram114_checked

def box27034_6 : CoherenceTree 12 := .box box27034_6_gram0

theorem box27034_6_checked : box27034_6.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27034_6_gram0)
    box27034_6_start_eq box27034_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
