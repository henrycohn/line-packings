module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.box11133_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.box11133_15_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.box11133_15_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.box11133_15_gram64

/-! # Gram checks for row 11133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11133_15_gram2 : Tree 12 := .split 1 0x3210 3 6 (70711942582191) box11133_15_gram3 box11133_15_gram28
private theorem box11133_15_gram2_checked : box11133_15_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram2_run box11133_15_gram2_left_eq box11133_15_gram2_right_eq box11133_15_gram3_checked box11133_15_gram28_checked

def box11133_15_gram1 : Tree 12 := .split 0 0x0 3 4 (105118430348348) box11133_15_gram2 box11133_15_gram63
private theorem box11133_15_gram1_checked : box11133_15_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram1_run box11133_15_gram1_left_eq box11133_15_gram1_right_eq box11133_15_gram2_checked box11133_15_gram63_checked

def box11133_15_gram0 : Tree 12 := .split 3 0x74a2b0427261 3 6 (111547513210780) box11133_15_gram1 box11133_15_gram64
private theorem box11133_15_gram0_checked : box11133_15_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_start = true :=
  Tree.checkToFrom_split_eq box11133_15_gram0_run box11133_15_gram0_left_eq box11133_15_gram0_right_eq box11133_15_gram1_checked box11133_15_gram64_checked

def box11133_15 : CoherenceTree 12 := .box box11133_15_gram0

theorem box11133_15_checked : box11133_15.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11133_15_gram0)
    box11133_15_start_eq box11133_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
