module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box11.box23926_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box11.box23926_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box11.box23926_11_gram8

/-! # Gram checks for row 23926 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23926_11_gram2 : Tree 12 := .split 0 0x0 0 5 (189450475339347) box23926_11_gram3 box23926_11_gram8
private theorem box23926_11_gram2_checked : box23926_11_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_11_gram2_run box23926_11_gram2_left_eq box23926_11_gram2_right_eq box23926_11_gram3_checked box23926_11_gram8_checked

def box23926_11_gram0 : Tree 12 := .split 10 0x5021213032102130321042b6b062216021303210 0 5 (169940964843122) box23926_11_gram1 box23926_11_gram2
private theorem box23926_11_gram0_checked : box23926_11_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_11_start = true :=
  Tree.checkToFrom_split_eq box23926_11_gram0_run box23926_11_gram0_left_eq box23926_11_gram0_right_eq box23926_11_gram1_checked box23926_11_gram2_checked

def box23926_11 : CoherenceTree 12 := .box box23926_11_gram0

theorem box23926_11_checked : box23926_11.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23926_11_gram0)
    box23926_11_start_eq box23926_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
