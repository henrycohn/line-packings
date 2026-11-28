module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.box27704_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.box27704_15_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.box27704_15_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.box27704_15_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.box27704_15_gram96

/-! # Gram checks for row 27704 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_15_gram32 : Tree 12 := .split 1 0xa083 2 3 (61567976857384) box27704_15_gram33 box27704_15_gram50
private theorem box27704_15_gram32_checked : box27704_15_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram32_run box27704_15_gram32_left_eq box27704_15_gram32_right_eq box27704_15_gram33_checked box27704_15_gram50_checked

def box27704_15_gram2 : Tree 12 := .split 0 0x0 0 8 (77740127095028) box27704_15_gram3 box27704_15_gram32
private theorem box27704_15_gram2_checked : box27704_15_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram2_run box27704_15_gram2_left_eq box27704_15_gram2_right_eq box27704_15_gram3_checked box27704_15_gram32_checked

def box27704_15_gram1 : Tree 12 := .split 0 0x0 2 3 (93259581761167) box27704_15_gram2 box27704_15_gram71
private theorem box27704_15_gram1_checked : box27704_15_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram1_run box27704_15_gram1_left_eq box27704_15_gram1_right_eq box27704_15_gram2_checked box27704_15_gram71_checked

def box27704_15_gram0 : Tree 12 := .split 6 0x321021303210918486b3b963 0 8 (121726370613165) box27704_15_gram1 box27704_15_gram96
private theorem box27704_15_gram0_checked : box27704_15_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_start = true :=
  Tree.checkToFrom_split_eq box27704_15_gram0_run box27704_15_gram0_left_eq box27704_15_gram0_right_eq box27704_15_gram1_checked box27704_15_gram96_checked

def box27704_15 : CoherenceTree 12 := .box box27704_15_gram0

theorem box27704_15_checked : box27704_15.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27704_15_gram0)
    box27704_15_start_eq box27704_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
