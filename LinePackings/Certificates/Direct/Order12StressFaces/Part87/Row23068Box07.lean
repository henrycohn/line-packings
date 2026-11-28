module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.box23068_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.box23068_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.box23068_7_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.box23068_7_gram32

/-! # Gram checks for row 23068 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_7_gram3 : Tree 12 := .split 1 0x7032 1 11 (51365424012791) box23068_7_gram4 box23068_7_gram17
private theorem box23068_7_gram3_checked : box23068_7_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram3_run box23068_7_gram3_left_eq box23068_7_gram3_right_eq box23068_7_gram4_checked box23068_7_gram17_checked

def box23068_7_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 0 5 (163724394340710) box23068_7_gram2 box23068_7_gram3
private theorem box23068_7_gram1_checked : box23068_7_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_7_gram1_run box23068_7_gram1_left_eq box23068_7_gram1_right_eq box23068_7_gram2_checked box23068_7_gram3_checked

def box23068_7_gram0 : Tree 12 := .split 4 0x2153b48143903270 1 11 (81584246552803) box23068_7_gram1 box23068_7_gram32
private theorem box23068_7_gram0_checked : box23068_7_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_start = true :=
  Tree.checkToFrom_split_eq box23068_7_gram0_run box23068_7_gram0_left_eq box23068_7_gram0_right_eq box23068_7_gram1_checked box23068_7_gram32_checked

def box23068_7 : CoherenceTree 12 := .box box23068_7_gram0

theorem box23068_7_checked : box23068_7.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23068_7_gram0)
    box23068_7_start_eq box23068_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
