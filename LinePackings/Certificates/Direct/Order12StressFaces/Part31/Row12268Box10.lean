module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10.box12268_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10.box12268_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10.box12268_10_gram12

/-! # Gram checks for row 12268 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12268_10_gram2 : Tree 12 := .split 0 0x0 6 11 (-114965182942013) box12268_10_gram3 box12268_10_gram12
private theorem box12268_10_gram2_checked : box12268_10_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram2_run box12268_10_gram2_left_eq box12268_10_gram2_right_eq box12268_10_gram3_checked box12268_10_gram12_checked

def box12268_10_gram0 : Tree 12 := .split 9 0x321082b5b2a52130321074b9875340312130 6 8 (-114965182942013) box12268_10_gram1 box12268_10_gram2
private theorem box12268_10_gram0_checked : box12268_10_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_start = true :=
  Tree.checkToFrom_split_eq box12268_10_gram0_run box12268_10_gram0_left_eq box12268_10_gram0_right_eq box12268_10_gram1_checked box12268_10_gram2_checked

def box12268_10 : CoherenceTree 12 := .box box12268_10_gram0

theorem box12268_10_checked : box12268_10.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12268_10_gram0)
    box12268_10_start_eq box12268_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
