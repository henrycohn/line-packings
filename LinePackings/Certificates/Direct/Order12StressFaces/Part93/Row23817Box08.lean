module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.box23817_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.box23817_8_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.box23817_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.box23817_8_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.box23817_8_gram50

/-! # Gram checks for row 23817 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_8_gram11 : Tree 12 := .split 0 0x0 1 2 (83770129715390) box23817_8_gram12 box23817_8_gram29
private theorem box23817_8_gram11_checked : box23817_8_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram11_run box23817_8_gram11_left_eq box23817_8_gram11_right_eq box23817_8_gram12_checked box23817_8_gram29_checked

def box23817_8_gram38 : Tree 12 := .split 0 0x0 1 2 (83770129715390) box23817_8_gram39 box23817_8_gram50
private theorem box23817_8_gram38_checked : box23817_8_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram38_run box23817_8_gram38_left_eq box23817_8_gram38_right_eq box23817_8_gram39_checked box23817_8_gram50_checked

def box23817_8_gram10 : Tree 12 := .split 0 0x0 0 7 (170146463637413) box23817_8_gram11 box23817_8_gram38
private theorem box23817_8_gram10_checked : box23817_8_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram10_run box23817_8_gram10_left_eq box23817_8_gram10_right_eq box23817_8_gram11_checked box23817_8_gram38_checked

def box23817_8_gram0 : Tree 12 := .split 1 0xb062 0 7 (133180120973919) box23817_8_gram1 box23817_8_gram10
private theorem box23817_8_gram0_checked : box23817_8_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_start = true :=
  Tree.checkToFrom_split_eq box23817_8_gram0_run box23817_8_gram0_left_eq box23817_8_gram0_right_eq box23817_8_gram1_checked box23817_8_gram10_checked

def box23817_8 : CoherenceTree 12 := .box box23817_8_gram0

theorem box23817_8_checked : box23817_8.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23817_8_gram0)
    box23817_8_start_eq box23817_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
