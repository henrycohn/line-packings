module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box15.box17149_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box15.box17149_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box15.box17149_15_gram30

/-! # Gram checks for row 17149 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17149_15_gram1 : Tree 12 := .split 13 0x74a676a474a676a474a676a474a676a474a676a474a676a474a6 5 6 (127545689266931) box17149_15_gram2 box17149_15_gram5
private theorem box17149_15_gram1_checked : box17149_15_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_15_gram1_run box17149_15_gram1_left_eq box17149_15_gram1_right_eq box17149_15_gram2_checked box17149_15_gram5_checked

def box17149_15_gram0 : Tree 12 := .split 4 0x84b2764265429460 4 5 (119787614801520) box17149_15_gram1 box17149_15_gram30
private theorem box17149_15_gram0_checked : box17149_15_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_start = true :=
  Tree.checkToFrom_split_eq box17149_15_gram0_run box17149_15_gram0_left_eq box17149_15_gram0_right_eq box17149_15_gram1_checked box17149_15_gram30_checked

def box17149_15 : CoherenceTree 12 := .box box17149_15_gram0

theorem box17149_15_checked : box17149_15.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17149_15_gram0)
    box17149_15_start_eq box17149_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
