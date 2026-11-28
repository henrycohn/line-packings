module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.box30300_5_gram104

/-! # Gram checks for row 30300 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_5_gram18 : Tree 12 := .split 0 0x0 4 5 (89116408366095) box30300_5_gram19 box30300_5_gram30
private theorem box30300_5_gram18_checked : box30300_5_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram18_run box30300_5_gram18_left_eq box30300_5_gram18_right_eq box30300_5_gram19_checked box30300_5_gram30_checked

def box30300_5_gram6 : Tree 12 := .split 0 0x0 5 6 (62299897151799) box30300_5_gram7 box30300_5_gram18
private theorem box30300_5_gram6_checked : box30300_5_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram6_run box30300_5_gram6_left_eq box30300_5_gram6_right_eq box30300_5_gram7_checked box30300_5_gram18_checked

def box30300_5_gram2 : Tree 12 := .split 0 0x0 4 5 (65738790323292) box30300_5_gram3 box30300_5_gram6
private theorem box30300_5_gram2_checked : box30300_5_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram2_run box30300_5_gram2_left_eq box30300_5_gram2_right_eq box30300_5_gram3_checked box30300_5_gram6_checked

def box30300_5_gram1 : Tree 12 := .split 0 0x0 5 6 (105616240065913) box30300_5_gram2 box30300_5_gram51
private theorem box30300_5_gram1_checked : box30300_5_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram1_run box30300_5_gram1_left_eq box30300_5_gram1_right_eq box30300_5_gram2_checked box30300_5_gram51_checked

def box30300_5_gram80 : Tree 12 := .split 0 0x0 5 6 (48464862780134) box30300_5_gram81 box30300_5_gram90
private theorem box30300_5_gram80_checked : box30300_5_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram79_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram80_run box30300_5_gram80_left_eq box30300_5_gram80_right_eq box30300_5_gram81_checked box30300_5_gram90_checked

def box30300_5_gram79 : Tree 12 := .split 3 0x904140515486 4 5 (144897181660515) box30300_5_gram80 box30300_5_gram101
private theorem box30300_5_gram79_checked : box30300_5_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram79_run box30300_5_gram79_left_eq box30300_5_gram79_right_eq box30300_5_gram80_checked box30300_5_gram101_checked

def box30300_5_gram78 : Tree 12 := .split 4 0x5320a25450425041 5 6 (77946171322582) box30300_5_gram79 box30300_5_gram104
private theorem box30300_5_gram78_checked : box30300_5_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram78_run box30300_5_gram78_left_eq box30300_5_gram78_right_eq box30300_5_gram79_checked box30300_5_gram104_checked

def box30300_5_gram0 : Tree 12 := .split 5 0x6032326096b8b4987263 4 5 (112494026408898) box30300_5_gram1 box30300_5_gram78
private theorem box30300_5_gram0_checked : box30300_5_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_start = true :=
  Tree.checkToFrom_split_eq box30300_5_gram0_run box30300_5_gram0_left_eq box30300_5_gram0_right_eq box30300_5_gram1_checked box30300_5_gram78_checked

def box30300_5 : CoherenceTree 12 := .box box30300_5_gram0

theorem box30300_5_checked : box30300_5.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30300_5_gram0)
    box30300_5_start_eq box30300_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
