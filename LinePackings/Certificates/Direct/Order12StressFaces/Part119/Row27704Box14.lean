module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.box27704_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.box27704_14_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.box27704_14_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.box27704_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.box27704_14_gram78

/-! # Gram checks for row 27704 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_14_gram26 : Tree 12 := .split 1 0xa083 2 3 (60606597705365) box27704_14_gram27 box27704_14_gram42
private theorem box27704_14_gram26_checked : box27704_14_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram26_run box27704_14_gram26_left_eq box27704_14_gram26_right_eq box27704_14_gram27_checked box27704_14_gram42_checked

def box27704_14_gram2 : Tree 12 := .split 0 0x0 0 8 (76870494558632) box27704_14_gram3 box27704_14_gram26
private theorem box27704_14_gram2_checked : box27704_14_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram2_run box27704_14_gram2_left_eq box27704_14_gram2_right_eq box27704_14_gram3_checked box27704_14_gram26_checked

def box27704_14_gram1 : Tree 12 := .split 0 0x0 2 3 (92434833152021) box27704_14_gram2 box27704_14_gram57
private theorem box27704_14_gram1_checked : box27704_14_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram1_run box27704_14_gram1_left_eq box27704_14_gram1_right_eq box27704_14_gram2_checked box27704_14_gram57_checked

def box27704_14_gram0 : Tree 12 := .split 1 0xb963 0 8 (121023470286590) box27704_14_gram1 box27704_14_gram78
private theorem box27704_14_gram0_checked : box27704_14_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_start = true :=
  Tree.checkToFrom_split_eq box27704_14_gram0_run box27704_14_gram0_left_eq box27704_14_gram0_right_eq box27704_14_gram1_checked box27704_14_gram78_checked

def box27704_14 : CoherenceTree 12 := .box box27704_14_gram0

theorem box27704_14_checked : box27704_14.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27704_14_gram0)
    box27704_14_start_eq box27704_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
