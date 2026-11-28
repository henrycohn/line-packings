module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.box11133_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.box11133_14_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.box11133_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.box11133_14_gram58

/-! # Gram checks for row 11133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11133_14_gram2 : Tree 12 := .split 1 0x3210 3 6 (70460929607076) box11133_14_gram3 box11133_14_gram24
private theorem box11133_14_gram2_checked : box11133_14_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram2_run box11133_14_gram2_left_eq box11133_14_gram2_right_eq box11133_14_gram3_checked box11133_14_gram24_checked

def box11133_14_gram1 : Tree 12 := .split 0 0x0 3 4 (105567968823889) box11133_14_gram2 box11133_14_gram57
private theorem box11133_14_gram1_checked : box11133_14_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram1_run box11133_14_gram1_left_eq box11133_14_gram1_right_eq box11133_14_gram2_checked box11133_14_gram57_checked

def box11133_14_gram0 : Tree 12 := .split 4 0x84a995a774a27261 3 6 (112143496955442) box11133_14_gram1 box11133_14_gram58
private theorem box11133_14_gram0_checked : box11133_14_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_start = true :=
  Tree.checkToFrom_split_eq box11133_14_gram0_run box11133_14_gram0_left_eq box11133_14_gram0_right_eq box11133_14_gram1_checked box11133_14_gram58_checked

def box11133_14 : CoherenceTree 12 := .box box11133_14_gram0

theorem box11133_14_checked : box11133_14.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11133_14_gram0)
    box11133_14_start_eq box11133_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
