module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.box17501_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.box17501_14_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.box17501_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.box17501_14_gram32

/-! # Gram checks for row 17501 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17501_14_gram2 : Tree 12 := .split 0 0x0 3 6 (-164191656871557) box17501_14_gram3 box17501_14_gram8
private theorem box17501_14_gram2_checked : box17501_14_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram2_run box17501_14_gram2_left_eq box17501_14_gram2_right_eq box17501_14_gram3_checked box17501_14_gram8_checked

def box17501_14_gram1 : Tree 12 := .split 0 0x0 2 3 (78067855290594) box17501_14_gram2 box17501_14_gram31
private theorem box17501_14_gram1_checked : box17501_14_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram1_run box17501_14_gram1_left_eq box17501_14_gram1_right_eq box17501_14_gram2_checked box17501_14_gram31_checked

def box17501_14_gram0 : Tree 12 := .split 5 0x426543813280649584b2 3 6 (-119053892000608) box17501_14_gram1 box17501_14_gram32
private theorem box17501_14_gram0_checked : box17501_14_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_start = true :=
  Tree.checkToFrom_split_eq box17501_14_gram0_run box17501_14_gram0_left_eq box17501_14_gram0_right_eq box17501_14_gram1_checked box17501_14_gram32_checked

def box17501_14 : CoherenceTree 12 := .box box17501_14_gram0

theorem box17501_14_checked : box17501_14.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17501_14_gram0)
    box17501_14_start_eq box17501_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
