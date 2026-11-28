module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.box11439_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.box11439_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.box11439_14_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.box11439_14_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.box11439_14_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.box11439_14_gram84

/-! # Gram checks for row 11439 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_14_gram5 : Tree 12 := .split 0 0x0 3 5 (-71794378605327) box11439_14_gram6 box11439_14_gram23
private theorem box11439_14_gram5_checked : box11439_14_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram5_run box11439_14_gram5_left_eq box11439_14_gram5_right_eq box11439_14_gram6_checked box11439_14_gram23_checked

def box11439_14_gram4 : Tree 12 := .split 0 0x0 3 10 (-164191656871557) box11439_14_gram5 box11439_14_gram34
private theorem box11439_14_gram4_checked : box11439_14_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram4_run box11439_14_gram4_left_eq box11439_14_gram4_right_eq box11439_14_gram5_checked box11439_14_gram34_checked

def box11439_14_gram3 : Tree 12 := .split 0 0x0 0 5 (113890835932555) box11439_14_gram4 box11439_14_gram63
private theorem box11439_14_gram3_checked : box11439_14_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram3_run box11439_14_gram3_left_eq box11439_14_gram3_right_eq box11439_14_gram4_checked box11439_14_gram63_checked

def box11439_14_gram1 : Tree 12 := .split 0 0x0 3 5 (-114810394951943) box11439_14_gram2 box11439_14_gram3
private theorem box11439_14_gram1_checked : box11439_14_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram1_run box11439_14_gram1_left_eq box11439_14_gram1_right_eq box11439_14_gram2_checked box11439_14_gram3_checked

def box11439_14_gram0 : Tree 12 := .split 8 0x403121304253b3726372507243713270 3 10 (-119053892000608) box11439_14_gram1 box11439_14_gram84
private theorem box11439_14_gram0_checked : box11439_14_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_start = true :=
  Tree.checkToFrom_split_eq box11439_14_gram0_run box11439_14_gram0_left_eq box11439_14_gram0_right_eq box11439_14_gram1_checked box11439_14_gram84_checked

def box11439_14 : CoherenceTree 12 := .box box11439_14_gram0

theorem box11439_14_checked : box11439_14.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11439_14_gram0)
    box11439_14_start_eq box11439_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
