module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11.box12268_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11.box12268_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11.box12268_11_gram12

/-! # Gram checks for row 12268 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12268_11_gram2 : Tree 12 := .split 0 0x0 6 11 (-115052523533645) box12268_11_gram3 box12268_11_gram12
private theorem box12268_11_gram2_checked : box12268_11_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram2_run box12268_11_gram2_left_eq box12268_11_gram2_right_eq box12268_11_gram3_checked box12268_11_gram12_checked

def box12268_11_gram0 : Tree 12 := .split 15 0x3210213032102130321082b5b2a521303210213032102130321074b98753 6 8 (-115052523533645) box12268_11_gram1 box12268_11_gram2
private theorem box12268_11_gram0_checked : box12268_11_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_start = true :=
  Tree.checkToFrom_split_eq box12268_11_gram0_run box12268_11_gram0_left_eq box12268_11_gram0_right_eq box12268_11_gram1_checked box12268_11_gram2_checked

def box12268_11 : CoherenceTree 12 := .box box12268_11_gram0

theorem box12268_11_checked : box12268_11.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12268_11_gram0)
    box12268_11_start_eq box12268_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
