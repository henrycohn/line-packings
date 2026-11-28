module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.box17149_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.box17149_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.box17149_11_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.box17149_11_gram38

/-! # Gram checks for row 17149 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17149_11_gram3 : Tree 12 := .split 0 0x0 4 5 (71177256309250) box17149_11_gram4 box17149_11_gram31
private theorem box17149_11_gram3_checked : box17149_11_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_11_gram3_run box17149_11_gram3_left_eq box17149_11_gram3_right_eq box17149_11_gram4_checked box17149_11_gram31_checked

def box17149_11_gram1 : Tree 12 := .split 7 0x74a676a474a676a474a676a474a6 5 6 (123237692823272) box17149_11_gram2 box17149_11_gram3
private theorem box17149_11_gram1_checked : box17149_11_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram1_run box17149_11_gram1_left_eq box17149_11_gram1_right_eq box17149_11_gram2_checked box17149_11_gram3_checked

def box17149_11_gram0 : Tree 12 := .split 2 0x84b27642 4 5 (116858542213402) box17149_11_gram1 box17149_11_gram38
private theorem box17149_11_gram0_checked : box17149_11_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_start = true :=
  Tree.checkToFrom_split_eq box17149_11_gram0_run box17149_11_gram0_left_eq box17149_11_gram0_right_eq box17149_11_gram1_checked box17149_11_gram38_checked

def box17149_11 : CoherenceTree 12 := .box box17149_11_gram0

theorem box17149_11_checked : box17149_11.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17149_11_gram0)
    box17149_11_start_eq box17149_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
