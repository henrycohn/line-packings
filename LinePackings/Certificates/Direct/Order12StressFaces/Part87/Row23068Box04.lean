module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.box23068_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.box23068_4_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.box23068_4_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.box23068_4_gram28

/-! # Gram checks for row 23068 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_4_gram3 : Tree 12 := .split 0 0x0 1 11 (49032065665955) box23068_4_gram4 box23068_4_gram13
private theorem box23068_4_gram3_checked : box23068_4_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram3_run box23068_4_gram3_left_eq box23068_4_gram3_right_eq box23068_4_gram4_checked box23068_4_gram13_checked

def box23068_4_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 0 5 (162541575969715) box23068_4_gram2 box23068_4_gram3
private theorem box23068_4_gram1_checked : box23068_4_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_4_gram1_run box23068_4_gram1_left_eq box23068_4_gram1_right_eq box23068_4_gram2_checked box23068_4_gram3_checked

def box23068_4_gram0 : Tree 12 := .split 15 0x71207094746021303210215370322130321021532130a581b48143903270 1 11 (80159191404001) box23068_4_gram1 box23068_4_gram28
private theorem box23068_4_gram0_checked : box23068_4_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_start = true :=
  Tree.checkToFrom_split_eq box23068_4_gram0_run box23068_4_gram0_left_eq box23068_4_gram0_right_eq box23068_4_gram1_checked box23068_4_gram28_checked

def box23068_4 : CoherenceTree 12 := .box box23068_4_gram0

theorem box23068_4_checked : box23068_4.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23068_4_gram0)
    box23068_4_start_eq box23068_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
