module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13.box17149_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13.box17149_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13.box17149_13_gram38

/-! # Gram checks for row 17149 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17149_13_gram1 : Tree 12 := .split 7 0x74a676a474a676a474a676a474a6 5 6 (125268745331886) box17149_13_gram2 box17149_13_gram5
private theorem box17149_13_gram1_checked : box17149_13_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram1_run box17149_13_gram1_left_eq box17149_13_gram1_right_eq box17149_13_gram2_checked box17149_13_gram5_checked

def box17149_13_gram0 : Tree 12 := .split 2 0x84b27642 4 5 (118321138968950) box17149_13_gram1 box17149_13_gram38
private theorem box17149_13_gram0_checked : box17149_13_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_start = true :=
  Tree.checkToFrom_split_eq box17149_13_gram0_run box17149_13_gram0_left_eq box17149_13_gram0_right_eq box17149_13_gram1_checked box17149_13_gram38_checked

def box17149_13 : CoherenceTree 12 := .box box17149_13_gram0

theorem box17149_13_checked : box17149_13.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17149_13_gram0)
    box17149_13_start_eq box17149_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
