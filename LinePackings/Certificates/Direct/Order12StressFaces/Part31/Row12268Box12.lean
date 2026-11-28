module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.box12268_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.box12268_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.box12268_12_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.box12268_12_gram24

/-! # Gram checks for row 12268 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12268_12_gram12 : Tree 12 := .split 0 0x0 6 8 (-70861200318567) box12268_12_gram13 box12268_12_gram24
private theorem box12268_12_gram12_checked : box12268_12_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram12_run box12268_12_gram12_left_eq box12268_12_gram12_right_eq box12268_12_gram13_checked box12268_12_gram24_checked

def box12268_12_gram2 : Tree 12 := .split 0 0x0 6 11 (-115134239152676) box12268_12_gram3 box12268_12_gram12
private theorem box12268_12_gram2_checked : box12268_12_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram2_run box12268_12_gram2_left_eq box12268_12_gram2_right_eq box12268_12_gram3_checked box12268_12_gram12_checked

def box12268_12_gram0 : Tree 12 := .split 12 0x3210213032102130321082b5b2a521303210213074b98753 6 8 (-115134239152676) box12268_12_gram1 box12268_12_gram2
private theorem box12268_12_gram0_checked : box12268_12_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_start = true :=
  Tree.checkToFrom_split_eq box12268_12_gram0_run box12268_12_gram0_left_eq box12268_12_gram0_right_eq box12268_12_gram1_checked box12268_12_gram2_checked

def box12268_12 : CoherenceTree 12 := .box box12268_12_gram0

theorem box12268_12_checked : box12268_12.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12268_12_gram0)
    box12268_12_start_eq box12268_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
