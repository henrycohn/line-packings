module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.box30300_4_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.box30300_4_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.box30300_4_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.box30300_4_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.box30300_4_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.box30300_4_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.box30300_4_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.box30300_4_gram106

/-! # Gram checks for row 30300 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_4_gram6 : Tree 12 := .split 0 0x0 5 6 (61669135916082) box30300_4_gram7 box30300_4_gram18
private theorem box30300_4_gram6_checked : box30300_4_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram6_run box30300_4_gram6_left_eq box30300_4_gram6_right_eq box30300_4_gram7_checked box30300_4_gram18_checked

def box30300_4_gram2 : Tree 12 := .split 0 0x0 4 5 (64837470614226) box30300_4_gram3 box30300_4_gram6
private theorem box30300_4_gram2_checked : box30300_4_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram2_run box30300_4_gram2_left_eq box30300_4_gram2_right_eq box30300_4_gram3_checked box30300_4_gram6_checked

def box30300_4_gram1 : Tree 12 := .split 0 0x0 5 6 (105433331904254) box30300_4_gram2 box30300_4_gram49
private theorem box30300_4_gram1_checked : box30300_4_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram1_run box30300_4_gram1_left_eq box30300_4_gram1_right_eq box30300_4_gram2_checked box30300_4_gram49_checked

def box30300_4_gram80 : Tree 12 := .split 0 0x0 5 6 (47895991561838) box30300_4_gram81 box30300_4_gram90
private theorem box30300_4_gram80_checked : box30300_4_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram79_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram80_run box30300_4_gram80_left_eq box30300_4_gram80_right_eq box30300_4_gram81_checked box30300_4_gram90_checked

def box30300_4_gram79 : Tree 12 := .split 2 0x91545486 4 5 (145348873043153) box30300_4_gram80 box30300_4_gram101
private theorem box30300_4_gram79_checked : box30300_4_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram78_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram79_run box30300_4_gram79_left_eq box30300_4_gram79_right_eq box30300_4_gram80_checked box30300_4_gram101_checked

def box30300_4_gram78 : Tree 12 := .split 4 0x5320a25450425041 5 6 (77887043195766) box30300_4_gram79 box30300_4_gram106
private theorem box30300_4_gram78_checked : box30300_4_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram78_run box30300_4_gram78_left_eq box30300_4_gram78_right_eq box30300_4_gram79_checked box30300_4_gram106_checked

def box30300_4_gram0 : Tree 12 := .split 3 0x326096b8b498 4 5 (111770001300543) box30300_4_gram1 box30300_4_gram78
private theorem box30300_4_gram0_checked : box30300_4_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_start = true :=
  Tree.checkToFrom_split_eq box30300_4_gram0_run box30300_4_gram0_left_eq box30300_4_gram0_right_eq box30300_4_gram1_checked box30300_4_gram78_checked

def box30300_4 : CoherenceTree 12 := .box box30300_4_gram0

theorem box30300_4_checked : box30300_4.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30300_4_gram0)
    box30300_4_start_eq box30300_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
