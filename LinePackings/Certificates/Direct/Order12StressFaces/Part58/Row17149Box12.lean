module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box12.box17149_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box12.box17149_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box12.box17149_12_gram38

/-! # Gram checks for row 17149 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17149_12_gram1 : Tree 12 := .split 13 0x74a676a474a676a474a676a474a676a474a676a474a676a474a6 5 6 (124223900358785) box17149_12_gram2 box17149_12_gram3
private theorem box17149_12_gram1_checked : box17149_12_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_12_gram1_run box17149_12_gram1_left_eq box17149_12_gram1_right_eq box17149_12_gram2_checked box17149_12_gram3_checked

def box17149_12_gram0 : Tree 12 := .split 2 0x84b27642 4 5 (117589355706549) box17149_12_gram1 box17149_12_gram38
private theorem box17149_12_gram0_checked : box17149_12_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_12_start = true :=
  Tree.checkToFrom_split_eq box17149_12_gram0_run box17149_12_gram0_left_eq box17149_12_gram0_right_eq box17149_12_gram1_checked box17149_12_gram38_checked

def box17149_12 : CoherenceTree 12 := .box box17149_12_gram0

theorem box17149_12_checked : box17149_12.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17149_12_gram0)
    box17149_12_start_eq box17149_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
