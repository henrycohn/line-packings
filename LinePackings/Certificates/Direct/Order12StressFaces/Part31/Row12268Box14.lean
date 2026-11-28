module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.box12268_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.box12268_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.box12268_14_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.box12268_14_gram24

/-! # Gram checks for row 12268 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12268_14_gram12 : Tree 12 := .split 0 0x0 6 8 (-72029283308754) box12268_14_gram13 box12268_14_gram24
private theorem box12268_14_gram12_checked : box12268_14_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram12_run box12268_14_gram12_left_eq box12268_14_gram12_right_eq box12268_14_gram13_checked box12268_14_gram24_checked

def box12268_14_gram2 : Tree 12 := .split 0 0x0 6 11 (-114810394951943) box12268_14_gram3 box12268_14_gram12
private theorem box12268_14_gram2_checked : box12268_14_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram2_run box12268_14_gram2_left_eq box12268_14_gram2_right_eq box12268_14_gram3_checked box12268_14_gram12_checked

def box12268_14_gram0 : Tree 12 := .split 9 0x3210213032102130321082b5213074b98753 6 8 (-115280204358798) box12268_14_gram1 box12268_14_gram2
private theorem box12268_14_gram0_checked : box12268_14_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_start = true :=
  Tree.checkToFrom_split_eq box12268_14_gram0_run box12268_14_gram0_left_eq box12268_14_gram0_right_eq box12268_14_gram1_checked box12268_14_gram2_checked

def box12268_14 : CoherenceTree 12 := .box box12268_14_gram0

theorem box12268_14_checked : box12268_14.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12268_14_gram0)
    box12268_14_start_eq box12268_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
