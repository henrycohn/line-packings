module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.box17149_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.box17149_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.box17149_9_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.box17149_9_gram40

/-! # Gram checks for row 17149 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17149_9_gram3 : Tree 12 := .split 0 0x0 4 5 (69358615698395) box17149_9_gram4 box17149_9_gram31
private theorem box17149_9_gram3_checked : box17149_9_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_9_gram3_run box17149_9_gram3_left_eq box17149_9_gram3_right_eq box17149_9_gram4_checked box17149_9_gram31_checked

def box17149_9_gram1 : Tree 12 := .split 9 0x74a676a474a676a474a676a474a676a474a6 5 6 (121430691067242) box17149_9_gram2 box17149_9_gram3
private theorem box17149_9_gram1_checked : box17149_9_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram1_run box17149_9_gram1_left_eq box17149_9_gram1_right_eq box17149_9_gram2_checked box17149_9_gram3_checked

def box17149_9_gram0 : Tree 12 := .split 3 0x764240212140 4 5 (115399824534877) box17149_9_gram1 box17149_9_gram40
private theorem box17149_9_gram0_checked : box17149_9_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_start = true :=
  Tree.checkToFrom_split_eq box17149_9_gram0_run box17149_9_gram0_left_eq box17149_9_gram0_right_eq box17149_9_gram1_checked box17149_9_gram40_checked

def box17149_9 : CoherenceTree 12 := .box box17149_9_gram0

theorem box17149_9_checked : box17149_9.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17149_9_gram0)
    box17149_9_start_eq box17149_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
