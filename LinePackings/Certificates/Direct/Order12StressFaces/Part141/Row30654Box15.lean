module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box15.box30654_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box15.box30654_15_gram28

/-! # Gram checks for row 30654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_15_gram0 : Tree 12 := .split 6 0x53b842a786b5a384b47376a2 6 7 (115344141586572) box30654_15_gram1 box30654_15_gram28
private theorem box30654_15_gram0_checked : box30654_15_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_start = true :=
  Tree.checkToFrom_split_eq box30654_15_gram0_run box30654_15_gram0_left_eq box30654_15_gram0_right_eq box30654_15_gram1_checked box30654_15_gram28_checked

def box30654_15 : CoherenceTree 12 := .box box30654_15_gram0

theorem box30654_15_checked : box30654_15.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30654_15_gram0)
    box30654_15_start_eq box30654_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
