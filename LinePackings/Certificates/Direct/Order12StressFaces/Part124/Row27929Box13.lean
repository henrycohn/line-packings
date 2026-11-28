module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.box27929_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.box27929_13_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.box27929_13_gram58

/-! # Gram checks for row 27929 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27929_13_gram1 : Tree 12 := .split 0 0x0 0 7 (101367755725341) box27929_13_gram2 box27929_13_gram27
private theorem box27929_13_gram1_checked : box27929_13_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram1_run box27929_13_gram1_left_eq box27929_13_gram1_right_eq box27929_13_gram2_checked box27929_13_gram27_checked

def box27929_13_gram0 : Tree 12 := .split 4 0xa184756370926481 3 7 (121023470286590) box27929_13_gram1 box27929_13_gram58
private theorem box27929_13_gram0_checked : box27929_13_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_start = true :=
  Tree.checkToFrom_split_eq box27929_13_gram0_run box27929_13_gram0_left_eq box27929_13_gram0_right_eq box27929_13_gram1_checked box27929_13_gram58_checked

def box27929_13 : CoherenceTree 12 := .box box27929_13_gram0

theorem box27929_13_checked : box27929_13.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27929_13_gram0)
    box27929_13_start_eq box27929_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
