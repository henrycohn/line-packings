module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.box23817_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.box23817_7_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.box23817_7_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.box23817_7_gram48

/-! # Gram checks for row 23817 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_7_gram38 : Tree 12 := .split 0 0x0 1 2 (82969764997616) box23817_7_gram39 box23817_7_gram48
private theorem box23817_7_gram38_checked : box23817_7_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram38_run box23817_7_gram38_left_eq box23817_7_gram38_right_eq box23817_7_gram39_checked box23817_7_gram48_checked

def box23817_7_gram10 : Tree 12 := .split 1 0x2160 0 7 (169636994616603) box23817_7_gram11 box23817_7_gram38
private theorem box23817_7_gram10_checked : box23817_7_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram10_run box23817_7_gram10_left_eq box23817_7_gram10_right_eq box23817_7_gram11_checked box23817_7_gram38_checked

def box23817_7_gram0 : Tree 12 := .split 1 0xb062 0 7 (132530618839231) box23817_7_gram1 box23817_7_gram10
private theorem box23817_7_gram0_checked : box23817_7_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_start = true :=
  Tree.checkToFrom_split_eq box23817_7_gram0_run box23817_7_gram0_left_eq box23817_7_gram0_right_eq box23817_7_gram1_checked box23817_7_gram10_checked

def box23817_7 : CoherenceTree 12 := .box box23817_7_gram0

theorem box23817_7_checked : box23817_7.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23817_7_gram0)
    box23817_7_start_eq box23817_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
