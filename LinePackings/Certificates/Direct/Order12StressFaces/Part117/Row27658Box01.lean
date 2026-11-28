module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.box27658_1_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.box27658_1_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.box27658_1_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.box27658_1_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.box27658_1_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.box27658_1_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.box27658_1_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.box27658_1_gram100

/-! # Gram checks for row 27658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_1_gram2 : Tree 12 := .split 1 0x8271 0 7 (62142239410324) box27658_1_gram3 box27658_1_gram16
private theorem box27658_1_gram2_checked : box27658_1_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram2_run box27658_1_gram2_left_eq box27658_1_gram2_right_eq box27658_1_gram3_checked box27658_1_gram16_checked

def box27658_1_gram48 : Tree 12 := .split 2 0x85415471 0 7 (85872992000666) box27658_1_gram49 box27658_1_gram56
private theorem box27658_1_gram48_checked : box27658_1_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram47_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram48_run box27658_1_gram48_left_eq box27658_1_gram48_right_eq box27658_1_gram49_checked box27658_1_gram56_checked

def box27658_1_gram47 : Tree 12 := .split 0 0x0 1 7 (-59410368418913) box27658_1_gram48 box27658_1_gram77
private theorem box27658_1_gram47_checked : box27658_1_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram45_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram47_run box27658_1_gram47_left_eq box27658_1_gram47_right_eq box27658_1_gram48_checked box27658_1_gram77_checked

def box27658_1_gram45 : Tree 12 := .split 0 0x0 0 7 (62142239410324) box27658_1_gram46 box27658_1_gram47
private theorem box27658_1_gram45_checked : box27658_1_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram45_run box27658_1_gram45_left_eq box27658_1_gram45_right_eq box27658_1_gram46_checked box27658_1_gram47_checked

def box27658_1_gram1 : Tree 12 := .split 0 0x0 1 7 (-104140002608186) box27658_1_gram2 box27658_1_gram45
private theorem box27658_1_gram1_checked : box27658_1_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram1_run box27658_1_gram1_left_eq box27658_1_gram1_right_eq box27658_1_gram2_checked box27658_1_gram45_checked

def box27658_1_gram78 : Tree 12 := .split 0 0x0 1 7 (-77507760610256) box27658_1_gram79 box27658_1_gram100
private theorem box27658_1_gram78_checked : box27658_1_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram78_run box27658_1_gram78_left_eq box27658_1_gram78_right_eq box27658_1_gram79_checked box27658_1_gram100_checked

def box27658_1_gram0 : Tree 12 := .split 4 0x3210b18495636152 0 7 (109603744591009) box27658_1_gram1 box27658_1_gram78
private theorem box27658_1_gram0_checked : box27658_1_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_start = true :=
  Tree.checkToFrom_split_eq box27658_1_gram0_run box27658_1_gram0_left_eq box27658_1_gram0_right_eq box27658_1_gram1_checked box27658_1_gram78_checked

def box27658_1 : CoherenceTree 12 := .box box27658_1_gram0

theorem box27658_1_checked : box27658_1.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27658_1_gram0)
    box27658_1_start_eq box27658_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
