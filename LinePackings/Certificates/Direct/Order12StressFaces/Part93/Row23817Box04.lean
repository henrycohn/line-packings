module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04.box23817_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04.box23817_4_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04.box23817_4_gram34

/-! # Gram checks for row 23817 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_4_gram10 : Tree 12 := .split 0 0x0 0 7 (168108595338233) box23817_4_gram11 box23817_4_gram34
private theorem box23817_4_gram10_checked : box23817_4_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram10_run box23817_4_gram10_left_eq box23817_4_gram10_right_eq box23817_4_gram11_checked box23817_4_gram34_checked

def box23817_4_gram0 : Tree 12 := .split 2 0xb0628531 0 7 (130582128003289) box23817_4_gram1 box23817_4_gram10
private theorem box23817_4_gram0_checked : box23817_4_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_start = true :=
  Tree.checkToFrom_split_eq box23817_4_gram0_run box23817_4_gram0_left_eq box23817_4_gram0_right_eq box23817_4_gram1_checked box23817_4_gram10_checked

def box23817_4 : CoherenceTree 12 := .box box23817_4_gram0

theorem box23817_4_checked : box23817_4.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23817_4_gram0)
    box23817_4_start_eq box23817_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
