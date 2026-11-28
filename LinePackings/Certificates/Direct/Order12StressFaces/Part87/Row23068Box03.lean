module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03.box23068_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03.box23068_3_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03.box23068_3_gram24

/-! # Gram checks for row 23068 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_3_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 0 5 (162140989418750) box23068_3_gram2 box23068_3_gram3
private theorem box23068_3_gram1_checked : box23068_3_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_3_gram1_run box23068_3_gram1_left_eq box23068_3_gram1_right_eq box23068_3_gram2_checked box23068_3_gram3_checked

def box23068_3_gram0 : Tree 12 := .split 17 0x2130712032107094215374602130321021537032213032102153b481439021303210 1 11 (79660310679953) box23068_3_gram1 box23068_3_gram24
private theorem box23068_3_gram0_checked : box23068_3_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_start = true :=
  Tree.checkToFrom_split_eq box23068_3_gram0_run box23068_3_gram0_left_eq box23068_3_gram0_right_eq box23068_3_gram1_checked box23068_3_gram24_checked

def box23068_3 : CoherenceTree 12 := .box box23068_3_gram0

theorem box23068_3_checked : box23068_3.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box23068_3_gram0)
    box23068_3_start_eq box23068_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
