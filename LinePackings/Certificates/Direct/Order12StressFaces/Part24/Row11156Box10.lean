module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.box11156_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.box11156_10_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.box11156_10_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.box11156_10_gram50

/-! # Gram checks for row 11156 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11156_10_gram2 : Tree 12 := .split 0 0x0 3 6 (68849600112887) box11156_10_gram3 box11156_10_gram20
private theorem box11156_10_gram2_checked : box11156_10_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram2_run box11156_10_gram2_left_eq box11156_10_gram2_right_eq box11156_10_gram3_checked box11156_10_gram20_checked

def box11156_10_gram1 : Tree 12 := .split 0 0x0 3 4 (103659857800506) box11156_10_gram2 box11156_10_gram49
private theorem box11156_10_gram1_checked : box11156_10_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram1_run box11156_10_gram1_left_eq box11156_10_gram1_right_eq box11156_10_gram2_checked box11156_10_gram49_checked

def box11156_10_gram0 : Tree 12 := .split 1 0xa042 3 6 (113293481361525) box11156_10_gram1 box11156_10_gram50
private theorem box11156_10_gram0_checked : box11156_10_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_start = true :=
  Tree.checkToFrom_split_eq box11156_10_gram0_run box11156_10_gram0_left_eq box11156_10_gram0_right_eq box11156_10_gram1_checked box11156_10_gram50_checked

def box11156_10 : CoherenceTree 12 := .box box11156_10_gram0

theorem box11156_10_checked : box11156_10.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11156_10_gram0)
    box11156_10_start_eq box11156_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
