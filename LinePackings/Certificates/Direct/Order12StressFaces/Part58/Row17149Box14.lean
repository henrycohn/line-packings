module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box14.box17149_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box14.box17149_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box14.box17149_14_gram34

/-! # Gram checks for row 17149 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17149_14_gram1 : Tree 12 := .split 9 0x74a676a474a676a474a676a474a676a474a6 5 6 (126375024546535) box17149_14_gram2 box17149_14_gram5
private theorem box17149_14_gram1_checked : box17149_14_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_14_gram1_run box17149_14_gram1_left_eq box17149_14_gram1_right_eq box17149_14_gram2_checked box17149_14_gram5_checked

def box17149_14_gram0 : Tree 12 := .split 6 0x4021214084b2764240219460 4 5 (119053892000608) box17149_14_gram1 box17149_14_gram34
private theorem box17149_14_gram0_checked : box17149_14_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_start = true :=
  Tree.checkToFrom_split_eq box17149_14_gram0_run box17149_14_gram0_left_eq box17149_14_gram0_right_eq box17149_14_gram1_checked box17149_14_gram34_checked

def box17149_14 : CoherenceTree 12 := .box box17149_14_gram0

theorem box17149_14_checked : box17149_14.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17149_14_gram0)
    box17149_14_start_eq box17149_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
