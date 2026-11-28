module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box12.box30396_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box12.box30396_12_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box12.box30396_12_gram30

/-! # Gram checks for row 30396 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30396_12_gram1 : Tree 12 := .split 2 0x90866120 0 6 (49703290329584) box30396_12_gram2 box30396_12_gram17
private theorem box30396_12_gram1_checked : box30396_12_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_12_gram1_run box30396_12_gram1_left_eq box30396_12_gram1_right_eq box30396_12_gram2_checked box30396_12_gram17_checked

def box30396_12_gram0 : Tree 12 := .split 11 0x6032326060328295b693a2637263a0637063b392a081 0 6 (70628218400458) box30396_12_gram1 box30396_12_gram30
private theorem box30396_12_gram0_checked : box30396_12_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_start = true :=
  Tree.checkToFrom_split_eq box30396_12_gram0_run box30396_12_gram0_left_eq box30396_12_gram0_right_eq box30396_12_gram1_checked box30396_12_gram30_checked

def box30396_12 : CoherenceTree 12 := .box box30396_12_gram0

theorem box30396_12_checked : box30396_12.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30396_12_gram0)
    box30396_12_start_eq box30396_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
