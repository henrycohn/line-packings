module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.box17149_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.box17149_8_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.box17149_8_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.box17149_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.box17149_8_gram38

/-! # Gram checks for row 17149 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17149_8_gram4 : Tree 12 := .split 0 0x0 5 6 (163856856065046) box17149_8_gram5 box17149_8_gram22
private theorem box17149_8_gram4_checked : box17149_8_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram4_run box17149_8_gram4_left_eq box17149_8_gram4_right_eq box17149_8_gram5_checked box17149_8_gram22_checked

def box17149_8_gram3 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box17149_8_gram4 box17149_8_gram29
private theorem box17149_8_gram3_checked : box17149_8_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_8_gram3_run box17149_8_gram3_left_eq box17149_8_gram3_right_eq box17149_8_gram4_checked box17149_8_gram29_checked

def box17149_8_gram1 : Tree 12 := .split 7 0x74a676a474a676a474a676a474a6 5 6 (120600905829185) box17149_8_gram2 box17149_8_gram3
private theorem box17149_8_gram1_checked : box17149_8_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram1_run box17149_8_gram1_left_eq box17149_8_gram1_right_eq box17149_8_gram2_checked box17149_8_gram3_checked

def box17149_8_gram0 : Tree 12 := .split 4 0xa096764240212140 4 5 (114671920349500) box17149_8_gram1 box17149_8_gram38
private theorem box17149_8_gram0_checked : box17149_8_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_start = true :=
  Tree.checkToFrom_split_eq box17149_8_gram0_run box17149_8_gram0_left_eq box17149_8_gram0_right_eq box17149_8_gram1_checked box17149_8_gram38_checked

def box17149_8 : CoherenceTree 12 := .box box17149_8_gram0

theorem box17149_8_checked : box17149_8.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17149_8_gram0)
    box17149_8_start_eq box17149_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
