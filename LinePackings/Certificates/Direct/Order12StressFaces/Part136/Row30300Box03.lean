module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.box30300_3_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.box30300_3_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.box30300_3_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.box30300_3_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.box30300_3_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.box30300_3_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.box30300_3_gram108

/-! # Gram checks for row 30300 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_3_gram6 : Tree 12 := .split 0 0x0 5 6 (61036999605240) box30300_3_gram7 box30300_3_gram18
private theorem box30300_3_gram6_checked : box30300_3_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram6_run box30300_3_gram6_left_eq box30300_3_gram6_right_eq box30300_3_gram7_checked box30300_3_gram18_checked

def box30300_3_gram2 : Tree 12 := .split 0 0x0 4 5 (63937605559042) box30300_3_gram3 box30300_3_gram6
private theorem box30300_3_gram2_checked : box30300_3_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram2_run box30300_3_gram2_left_eq box30300_3_gram2_right_eq box30300_3_gram3_checked box30300_3_gram6_checked

def box30300_3_gram1 : Tree 12 := .split 1 0x9154 5 6 (105245734053838) box30300_3_gram2 box30300_3_gram49
private theorem box30300_3_gram1_checked : box30300_3_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram1_run box30300_3_gram1_left_eq box30300_3_gram1_right_eq box30300_3_gram2_checked box30300_3_gram49_checked

def box30300_3_gram79 : Tree 12 := .split 2 0x40515486 4 5 (145795139040921) box30300_3_gram80 box30300_3_gram103
private theorem box30300_3_gram79_checked : box30300_3_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram78_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram79_run box30300_3_gram79_left_eq box30300_3_gram79_right_eq box30300_3_gram80_checked box30300_3_gram103_checked

def box30300_3_gram78 : Tree 12 := .split 4 0x5320a25450425041 5 6 (77820545077853) box30300_3_gram79 box30300_3_gram108
private theorem box30300_3_gram78_checked : box30300_3_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram78_run box30300_3_gram78_left_eq box30300_3_gram78_right_eq box30300_3_gram79_checked box30300_3_gram108_checked

def box30300_3_gram0 : Tree 12 := .split 4 0x6032326096b8b498 4 5 (111046945961443) box30300_3_gram1 box30300_3_gram78
private theorem box30300_3_gram0_checked : box30300_3_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_start = true :=
  Tree.checkToFrom_split_eq box30300_3_gram0_run box30300_3_gram0_left_eq box30300_3_gram0_right_eq box30300_3_gram1_checked box30300_3_gram78_checked

def box30300_3 : CoherenceTree 12 := .box box30300_3_gram0

theorem box30300_3_checked : box30300_3.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30300_3_gram0)
    box30300_3_start_eq box30300_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
