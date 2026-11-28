module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.box23068_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.box23068_6_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.box23068_6_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.box23068_6_gram30

/-! # Gram checks for row 23068 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_6_gram3 : Tree 12 := .split 0 0x0 1 11 (50592955275560) box23068_6_gram4 box23068_6_gram15
private theorem box23068_6_gram3_checked : box23068_6_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram3_run box23068_6_gram3_left_eq box23068_6_gram3_right_eq box23068_6_gram4_checked box23068_6_gram15_checked

def box23068_6_gram1 : Tree 12 := .split 8 0x50212130321021533210215321303210 0 5 (163333357309394) box23068_6_gram2 box23068_6_gram3
private theorem box23068_6_gram1_checked : box23068_6_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram1_run box23068_6_gram1_left_eq box23068_6_gram1_right_eq box23068_6_gram2_checked box23068_6_gram3_checked

def box23068_6_gram0 : Tree 12 := .split 17 0x71207094215370327460213032102153703221303210a2732153b481769043903270 1 11 (81121802465142) box23068_6_gram1 box23068_6_gram30
private theorem box23068_6_gram0_checked : box23068_6_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_start = true :=
  Tree.checkToFrom_split_eq box23068_6_gram0_run box23068_6_gram0_left_eq box23068_6_gram0_right_eq box23068_6_gram1_checked box23068_6_gram30_checked

def box23068_6 : CoherenceTree 12 := .box box23068_6_gram0

theorem box23068_6_checked : box23068_6.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23068_6_gram0)
    box23068_6_start_eq box23068_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
