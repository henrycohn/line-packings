module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.box27773_14_gram106

/-! # Gram checks for row 27773 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_14_gram22 : Tree 12 := .split 3 0x637276423210 0 5 (98946982422611) box27773_14_gram23 box27773_14_gram36
private theorem box27773_14_gram22_checked : box27773_14_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram22_run box27773_14_gram22_left_eq box27773_14_gram22_right_eq box27773_14_gram23_checked box27773_14_gram36_checked

def box27773_14_gram10 : Tree 12 := .split 0 0x0 1 2 (60606597546663) box27773_14_gram11 box27773_14_gram22
private theorem box27773_14_gram10_checked : box27773_14_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram10_run box27773_14_gram10_left_eq box27773_14_gram10_right_eq box27773_14_gram11_checked box27773_14_gram22_checked

def box27773_14_gram2 : Tree 12 := .split 0 0x0 0 5 (76870494558632) box27773_14_gram3 box27773_14_gram10
private theorem box27773_14_gram2_checked : box27773_14_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram2_run box27773_14_gram2_left_eq box27773_14_gram2_right_eq box27773_14_gram3_checked box27773_14_gram10_checked

def box27773_14_gram1 : Tree 12 := .split 0 0x0 1 2 (92434832834617) box27773_14_gram2 box27773_14_gram51
private theorem box27773_14_gram1_checked : box27773_14_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram1_run box27773_14_gram1_left_eq box27773_14_gram1_right_eq box27773_14_gram2_checked box27773_14_gram51_checked

def box27773_14_gram66 : Tree 12 := .split 1 0x4051 1 2 (60606597546663) box27773_14_gram67 box27773_14_gram84
private theorem box27773_14_gram66_checked : box27773_14_gram66.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram66_run box27773_14_gram66_left_eq box27773_14_gram66_right_eq box27773_14_gram67_checked box27773_14_gram84_checked

def box27773_14_gram65 : Tree 12 := .split 0 0x0 0 5 (165176446014548) box27773_14_gram66 box27773_14_gram101
private theorem box27773_14_gram65_checked : box27773_14_gram65.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram65_run box27773_14_gram65_left_eq box27773_14_gram65_right_eq box27773_14_gram66_checked box27773_14_gram101_checked

def box27773_14_gram64 : Tree 12 := .split 0 0x0 1 2 (92434832834617) box27773_14_gram65 box27773_14_gram106
private theorem box27773_14_gram64_checked : box27773_14_gram64.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram64_run box27773_14_gram64_left_eq box27773_14_gram64_right_eq box27773_14_gram65_checked box27773_14_gram106_checked

def box27773_14_gram0 : Tree 12 := .split 7 0x21303210a6b4b764b2649264a781 0 5 (121023470286590) box27773_14_gram1 box27773_14_gram64
private theorem box27773_14_gram0_checked : box27773_14_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_start = true :=
  Tree.checkToFrom_split_eq box27773_14_gram0_run box27773_14_gram0_left_eq box27773_14_gram0_right_eq box27773_14_gram1_checked box27773_14_gram64_checked

def box27773_14 : CoherenceTree 12 := .box box27773_14_gram0

theorem box27773_14_checked : box27773_14.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27773_14_gram0)
    box27773_14_start_eq box27773_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
