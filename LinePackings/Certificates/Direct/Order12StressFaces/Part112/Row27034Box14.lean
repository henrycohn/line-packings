module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.box27034_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.box27034_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.box27034_14_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.box27034_14_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.box27034_14_gram248
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.box27034_14_gram325
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.box27034_14_gram389
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.box27034_14_gram444

/-! # Gram checks for row 27034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_14_gram5 : Tree 12 := .split 0 0x0 4 6 (-119053892000608) box27034_14_gram6 box27034_14_gram85
private theorem box27034_14_gram5_checked : box27034_14_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram5_run box27034_14_gram5_left_eq box27034_14_gram5_right_eq box27034_14_gram6_checked box27034_14_gram85_checked

def box27034_14_gram1 : Tree 12 := .split 0 0x0 0 11 (-69434346294149) box27034_14_gram2 box27034_14_gram5
private theorem box27034_14_gram1_checked : box27034_14_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram1_run box27034_14_gram1_left_eq box27034_14_gram1_right_eq box27034_14_gram2_checked box27034_14_gram5_checked

def box27034_14_gram247 : Tree 12 := .split 1 0x6120 4 6 (-119053892000608) box27034_14_gram248 box27034_14_gram325
private theorem box27034_14_gram247_checked : box27034_14_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram149_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram247_run box27034_14_gram247_left_eq box27034_14_gram247_right_eq box27034_14_gram248_checked box27034_14_gram325_checked

def box27034_14_gram149 : Tree 12 := .split 0 0x0 0 6 (119053892000608) box27034_14_gram150 box27034_14_gram247
private theorem box27034_14_gram149_checked : box27034_14_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram149_run box27034_14_gram149_left_eq box27034_14_gram149_right_eq box27034_14_gram150_checked box27034_14_gram247_checked

def box27034_14_gram388 : Tree 12 := .split 0 0x0 0 6 (119053892000608) box27034_14_gram389 box27034_14_gram444
private theorem box27034_14_gram388_checked : box27034_14_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram148_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram388_run box27034_14_gram388_left_eq box27034_14_gram388_right_eq box27034_14_gram389_checked box27034_14_gram444_checked

def box27034_14_gram148 : Tree 12 := .split 0 0x0 0 11 (116408165730287) box27034_14_gram149 box27034_14_gram388
private theorem box27034_14_gram148_checked : box27034_14_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram148_run box27034_14_gram148_left_eq box27034_14_gram148_right_eq box27034_14_gram149_checked box27034_14_gram388_checked

def box27034_14_gram0 : Tree 12 := .split 9 0x4230213032102130321021303210b0512130 0 11 (23486909718069) box27034_14_gram1 box27034_14_gram148
private theorem box27034_14_gram0_checked : box27034_14_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_start = true :=
  Tree.checkToFrom_split_eq box27034_14_gram0_run box27034_14_gram0_left_eq box27034_14_gram0_right_eq box27034_14_gram1_checked box27034_14_gram148_checked

def box27034_14 : CoherenceTree 12 := .box box27034_14_gram0

theorem box27034_14_checked : box27034_14.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27034_14_gram0)
    box27034_14_start_eq box27034_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
