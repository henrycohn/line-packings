module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.box23068_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.box23068_5_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.box23068_5_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.box23068_5_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.box23068_5_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.box23068_5_gram44

/-! # Gram checks for row 23068 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_5_gram3 : Tree 12 := .split 0 0x0 1 11 (49815060025884) box23068_5_gram4 box23068_5_gram13
private theorem box23068_5_gram3_checked : box23068_5_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram3_run box23068_5_gram3_left_eq box23068_5_gram3_right_eq box23068_5_gram4_checked box23068_5_gram13_checked

def box23068_5_gram1 : Tree 12 := .split 3 0x502121303210 0 5 (162939057445933) box23068_5_gram2 box23068_5_gram3
private theorem box23068_5_gram1_checked : box23068_5_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram1_run box23068_5_gram1_left_eq box23068_5_gram1_right_eq box23068_5_gram2_checked box23068_5_gram3_checked

def box23068_5_gram30 : Tree 12 := .split 8 0x91737132321021532130321021535310 1 11 (110171551885461) box23068_5_gram31 box23068_5_gram44
private theorem box23068_5_gram30_checked : box23068_5_gram30.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram30_run box23068_5_gram30_left_eq box23068_5_gram30_right_eq box23068_5_gram31_checked box23068_5_gram44_checked

def box23068_5_gram28 : Tree 12 := .split 4 0xba81502121303210 0 5 (162939057445933) box23068_5_gram29 box23068_5_gram30
private theorem box23068_5_gram28_checked : box23068_5_gram28.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram28_run box23068_5_gram28_left_eq box23068_5_gram28_right_eq box23068_5_gram29_checked box23068_5_gram30_checked

def box23068_5_gram0 : Tree 12 := .split 19 0x71207094215370327460213032102153703221303210213032102153b481a531769043903270 1 11 (80646565814082) box23068_5_gram1 box23068_5_gram28
private theorem box23068_5_gram0_checked : box23068_5_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_start = true :=
  Tree.checkToFrom_split_eq box23068_5_gram0_run box23068_5_gram0_left_eq box23068_5_gram0_right_eq box23068_5_gram1_checked box23068_5_gram28_checked

def box23068_5 : CoherenceTree 12 := .box box23068_5_gram0

theorem box23068_5_checked : box23068_5.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box23068_5_gram0)
    box23068_5_start_eq box23068_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
