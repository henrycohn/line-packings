module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box07.box24082_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box07.box24082_7_gram2

/-! # Gram checks for row 24082 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box24082_7_gram0 : Tree 12 := .split 55 0x425340514321502132402140213042534051432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402130425340514321502132402140213042534051432150213240213042533240432121303210b041214021303210 0 5 (180261782052866) box24082_7_gram1 box24082_7_gram2
private theorem box24082_7_gram0_checked : box24082_7_gram0.checkToFrom row24082Orientation.signs (fun _ => false) box24082_7_start = true :=
  Tree.checkToFrom_split_eq box24082_7_gram0_run box24082_7_gram0_left_eq box24082_7_gram0_right_eq box24082_7_gram1_checked box24082_7_gram2_checked

def box24082_7 : CoherenceTree 12 := .box box24082_7_gram0

theorem box24082_7_checked : box24082_7.withAngles row24082Pattern row24082Orientation.signs row24082Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24082Pattern) (s := row24082Orientation.signs) (cuts := row24082Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box24082_7_gram0)
    box24082_7_start_eq box24082_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
