module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14.box12109_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14.box12109_14_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14.box12109_14_gram36

/-! # Gram checks for row 12109 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12109_14_gram1 : Tree 12 := .split 2 0xa2853280 2 3 (78067855290594) box12109_14_gram2 box12109_14_gram35
private theorem box12109_14_gram1_checked : box12109_14_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram1_run box12109_14_gram1_left_eq box12109_14_gram1_right_eq box12109_14_gram2_checked box12109_14_gram35_checked

def box12109_14_gram0 : Tree 12 := .split 7 0x403175b8a8976497a8b591744371 2 8 (-119053892000608) box12109_14_gram1 box12109_14_gram36
private theorem box12109_14_gram0_checked : box12109_14_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_start = true :=
  Tree.checkToFrom_split_eq box12109_14_gram0_run box12109_14_gram0_left_eq box12109_14_gram0_right_eq box12109_14_gram1_checked box12109_14_gram36_checked

def box12109_14 : CoherenceTree 12 := .box box12109_14_gram0

theorem box12109_14_checked : box12109_14.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12109_14_gram0)
    box12109_14_start_eq box12109_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
