module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box12.box23926_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box12.box23926_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box12.box23926_12_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box12.box23926_12_gram12

/-! # Gram checks for row 23926 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23926_12_gram8 : Tree 12 := .split 3 0x406154606052 0 5 (199614949326399) box23926_12_gram9 box23926_12_gram12
private theorem box23926_12_gram8_checked : box23926_12_gram8.checkToFrom row23926Orientation.signs (fun _ => false) box23926_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box23926_12_gram8_run box23926_12_gram8_left_eq box23926_12_gram8_right_eq box23926_12_gram9_checked box23926_12_gram12_checked

def box23926_12_gram2 : Tree 12 := .split 1 0xb051 0 5 (189900476910293) box23926_12_gram3 box23926_12_gram8
private theorem box23926_12_gram2_checked : box23926_12_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_12_gram2_run box23926_12_gram2_left_eq box23926_12_gram2_right_eq box23926_12_gram3_checked box23926_12_gram8_checked

def box23926_12_gram0 : Tree 12 := .split 9 0x502121303210b1522130321042b621602130 0 5 (170471532078080) box23926_12_gram1 box23926_12_gram2
private theorem box23926_12_gram0_checked : box23926_12_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_12_start = true :=
  Tree.checkToFrom_split_eq box23926_12_gram0_run box23926_12_gram0_left_eq box23926_12_gram0_right_eq box23926_12_gram1_checked box23926_12_gram2_checked

def box23926_12 : CoherenceTree 12 := .box box23926_12_gram0

theorem box23926_12_checked : box23926_12.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23926_12_gram0)
    box23926_12_start_eq box23926_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
