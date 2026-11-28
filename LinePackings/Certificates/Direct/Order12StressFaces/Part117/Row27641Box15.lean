module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.box27641_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.box27641_15_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.box27641_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.box27641_15_gram46

/-! # Gram checks for row 27641 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27641_15_gram9 : Tree 12 := .split 1 0x8531 5 9 (-67409182540458) box27641_15_gram10 box27641_15_gram37
private theorem box27641_15_gram9_checked : box27641_15_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram9_run box27641_15_gram9_left_eq box27641_15_gram9_right_eq box27641_15_gram10_checked box27641_15_gram37_checked

def box27641_15_gram8 : Tree 12 := .split 0 0x0 1 9 (129400946044848) box27641_15_gram9 box27641_15_gram46
private theorem box27641_15_gram8_checked : box27641_15_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram8_run box27641_15_gram8_left_eq box27641_15_gram8_right_eq box27641_15_gram9_checked box27641_15_gram46_checked

def box27641_15_gram0 : Tree 12 := .split 1 0x9184 5 9 (-104941993127314) box27641_15_gram1 box27641_15_gram8
private theorem box27641_15_gram0_checked : box27641_15_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_start = true :=
  Tree.checkToFrom_split_eq box27641_15_gram0_run box27641_15_gram0_left_eq box27641_15_gram0_right_eq box27641_15_gram1_checked box27641_15_gram8_checked

def box27641_15 : CoherenceTree 12 := .box box27641_15_gram0

theorem box27641_15_checked : box27641_15.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27641_15_gram0)
    box27641_15_start_eq box27641_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
