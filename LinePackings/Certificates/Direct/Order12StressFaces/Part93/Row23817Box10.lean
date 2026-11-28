module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.box23817_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.box23817_10_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.box23817_10_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.box23817_10_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.box23817_10_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.box23817_10_gram56

/-! # Gram checks for row 23817 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_10_gram11 : Tree 12 := .split 0 0x0 1 2 (85376183153041) box23817_10_gram12 box23817_10_gram31
private theorem box23817_10_gram11_checked : box23817_10_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram11_run box23817_10_gram11_left_eq box23817_10_gram11_right_eq box23817_10_gram12_checked box23817_10_gram31_checked

def box23817_10_gram41 : Tree 12 := .split 11 0x60525021216032106152605250212160605250214210 0 7 (189508529227263) box23817_10_gram42 box23817_10_gram51
private theorem box23817_10_gram41_checked : box23817_10_gram41.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram41_run box23817_10_gram41_left_eq box23817_10_gram41_right_eq box23817_10_gram42_checked box23817_10_gram51_checked

def box23817_10_gram40 : Tree 12 := .split 0 0x0 1 2 (85376183153041) box23817_10_gram41 box23817_10_gram56
private theorem box23817_10_gram40_checked : box23817_10_gram40.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram40_run box23817_10_gram40_left_eq box23817_10_gram40_right_eq box23817_10_gram41_checked box23817_10_gram56_checked

def box23817_10_gram10 : Tree 12 := .split 0 0x0 0 7 (171165380339753) box23817_10_gram11 box23817_10_gram40
private theorem box23817_10_gram10_checked : box23817_10_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram10_run box23817_10_gram10_left_eq box23817_10_gram10_right_eq box23817_10_gram11_checked box23817_10_gram40_checked

def box23817_10_gram0 : Tree 12 := .split 1 0xb062 0 7 (134479082564733) box23817_10_gram1 box23817_10_gram10
private theorem box23817_10_gram0_checked : box23817_10_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_start = true :=
  Tree.checkToFrom_split_eq box23817_10_gram0_run box23817_10_gram0_left_eq box23817_10_gram0_right_eq box23817_10_gram1_checked box23817_10_gram10_checked

def box23817_10 : CoherenceTree 12 := .box box23817_10_gram0

theorem box23817_10_checked : box23817_10.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23817_10_gram0)
    box23817_10_start_eq box23817_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
