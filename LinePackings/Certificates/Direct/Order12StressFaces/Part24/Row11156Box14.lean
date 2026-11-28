module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.box11156_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.box11156_14_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.box11156_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.box11156_14_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.box11156_14_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.box11156_14_gram76

/-! # Gram checks for row 11156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11156_14_gram27 : Tree 12 := .split 0 0x0 3 6 (91302213281259) box11156_14_gram28 box11156_14_gram49
private theorem box11156_14_gram27_checked : box11156_14_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram27_run box11156_14_gram27_left_eq box11156_14_gram27_right_eq box11156_14_gram28_checked box11156_14_gram49_checked

def box11156_14_gram26 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11156_14_gram27 box11156_14_gram70
private theorem box11156_14_gram26_checked : box11156_14_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram26_run box11156_14_gram26_left_eq box11156_14_gram26_right_eq box11156_14_gram27_checked box11156_14_gram70_checked

def box11156_14_gram2 : Tree 12 := .split 1 0x3210 3 6 (70460929607076) box11156_14_gram3 box11156_14_gram26
private theorem box11156_14_gram2_checked : box11156_14_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram2_run box11156_14_gram2_left_eq box11156_14_gram2_right_eq box11156_14_gram3_checked box11156_14_gram26_checked

def box11156_14_gram1 : Tree 12 := .split 0 0x0 3 4 (105567968823889) box11156_14_gram2 box11156_14_gram75
private theorem box11156_14_gram1_checked : box11156_14_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram1_run box11156_14_gram1_left_eq box11156_14_gram1_right_eq box11156_14_gram2_checked box11156_14_gram75_checked

def box11156_14_gram0 : Tree 12 := .split 4 0xa1425142a0427261 3 6 (112143496955442) box11156_14_gram1 box11156_14_gram76
private theorem box11156_14_gram0_checked : box11156_14_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_start = true :=
  Tree.checkToFrom_split_eq box11156_14_gram0_run box11156_14_gram0_left_eq box11156_14_gram0_right_eq box11156_14_gram1_checked box11156_14_gram76_checked

def box11156_14 : CoherenceTree 12 := .box box11156_14_gram0

theorem box11156_14_checked : box11156_14.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11156_14_gram0)
    box11156_14_start_eq box11156_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
