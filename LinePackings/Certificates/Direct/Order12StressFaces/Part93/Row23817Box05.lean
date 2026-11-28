module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05.box23817_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05.box23817_5_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05.box23817_5_gram36

/-! # Gram checks for row 23817 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_5_gram10 : Tree 12 := .split 0 0x0 0 7 (168618056349347) box23817_5_gram11 box23817_5_gram36
private theorem box23817_5_gram10_checked : box23817_5_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram10_run box23817_5_gram10_left_eq box23817_5_gram10_right_eq box23817_5_gram11_checked box23817_5_gram36_checked

def box23817_5_gram0 : Tree 12 := .split 1 0xb062 0 7 (131231614118584) box23817_5_gram1 box23817_5_gram10
private theorem box23817_5_gram0_checked : box23817_5_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_start = true :=
  Tree.checkToFrom_split_eq box23817_5_gram0_run box23817_5_gram0_left_eq box23817_5_gram0_right_eq box23817_5_gram1_checked box23817_5_gram10_checked

def box23817_5 : CoherenceTree 12 := .box box23817_5_gram0

theorem box23817_5_checked : box23817_5.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box23817_5_gram0)
    box23817_5_start_eq box23817_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
