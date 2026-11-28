module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.box27688_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.box27688_10_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.box27688_10_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.box27688_10_gram74

/-! # Gram checks for row 27688 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27688_10_gram17 : Tree 12 := .split 0 0x0 1 7 (-69685450903132) box27688_10_gram18 box27688_10_gram57
private theorem box27688_10_gram17_checked : box27688_10_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram17_run box27688_10_gram17_left_eq box27688_10_gram17_right_eq box27688_10_gram18_checked box27688_10_gram57_checked

def box27688_10_gram16 : Tree 12 := .split 0 0x0 3 7 (100724898904024) box27688_10_gram17 box27688_10_gram74
private theorem box27688_10_gram16_checked : box27688_10_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram16_run box27688_10_gram16_left_eq box27688_10_gram16_right_eq box27688_10_gram17_checked box27688_10_gram74_checked

def box27688_10_gram0 : Tree 12 := .split 8 0x97b476b24351321073a8b27654812130 1 7 (-114965182942013) box27688_10_gram1 box27688_10_gram16
private theorem box27688_10_gram0_checked : box27688_10_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_start = true :=
  Tree.checkToFrom_split_eq box27688_10_gram0_run box27688_10_gram0_left_eq box27688_10_gram0_right_eq box27688_10_gram1_checked box27688_10_gram16_checked

def box27688_10 : CoherenceTree 12 := .box box27688_10_gram0

theorem box27688_10_checked : box27688_10.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27688_10_gram0)
    box27688_10_start_eq box27688_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
