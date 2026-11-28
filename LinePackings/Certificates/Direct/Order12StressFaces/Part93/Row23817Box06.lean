module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06.box23817_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06.box23817_6_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06.box23817_6_gram38

/-! # Gram checks for row 23817 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_6_gram10 : Tree 12 := .split 1 0x2130 0 7 (169127524136716) box23817_6_gram11 box23817_6_gram38
private theorem box23817_6_gram10_checked : box23817_6_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram10_run box23817_6_gram10_left_eq box23817_6_gram10_right_eq box23817_6_gram11_checked box23817_6_gram38_checked

def box23817_6_gram0 : Tree 12 := .split 1 0xb062 0 7 (131881113786390) box23817_6_gram1 box23817_6_gram10
private theorem box23817_6_gram0_checked : box23817_6_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_start = true :=
  Tree.checkToFrom_split_eq box23817_6_gram0_run box23817_6_gram0_left_eq box23817_6_gram0_right_eq box23817_6_gram1_checked box23817_6_gram10_checked

def box23817_6 : CoherenceTree 12 := .box box23817_6_gram0

theorem box23817_6_checked : box23817_6.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23817_6_gram0)
    box23817_6_start_eq box23817_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
