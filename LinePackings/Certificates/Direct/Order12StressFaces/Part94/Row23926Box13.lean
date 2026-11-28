module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box13.box23926_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box13.box23926_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box13.box23926_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box13.box23926_13_gram16

/-! # Gram checks for row 23926 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23926_13_gram10 : Tree 12 := .split 2 0x54606052 0 5 (200024574237665) box23926_13_gram11 box23926_13_gram16
private theorem box23926_13_gram10_checked : box23926_13_gram10.checkToFrom row23926Orientation.signs (fun _ => false) box23926_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box23926_13_gram10_run box23926_13_gram10_left_eq box23926_13_gram10_right_eq box23926_13_gram11_checked box23926_13_gram16_checked

def box23926_13_gram2 : Tree 12 := .split 1 0xb051 0 5 (190350290825891) box23926_13_gram3 box23926_13_gram10
private theorem box23926_13_gram2_checked : box23926_13_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_13_gram2_run box23926_13_gram2_left_eq box23926_13_gram2_right_eq box23926_13_gram3_checked box23926_13_gram10_checked

def box23926_13_gram0 : Tree 12 := .split 8 0xb15250212130321042b6216021303210 0 5 (171001724002343) box23926_13_gram1 box23926_13_gram2
private theorem box23926_13_gram0_checked : box23926_13_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_13_start = true :=
  Tree.checkToFrom_split_eq box23926_13_gram0_run box23926_13_gram0_left_eq box23926_13_gram0_right_eq box23926_13_gram1_checked box23926_13_gram2_checked

def box23926_13 : CoherenceTree 12 := .box box23926_13_gram0

theorem box23926_13_checked : box23926_13.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23926_13_gram0)
    box23926_13_start_eq box23926_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
