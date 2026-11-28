module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box12.box30204_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box12.box30204_12_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box12.box30204_12_gram20

/-! # Gram checks for row 30204 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30204_12_gram1 : Tree 12 := .split 1 0xa394 3 4 (54140974960956) box30204_12_gram2 box30204_12_gram7
private theorem box30204_12_gram1_checked : box30204_12_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_12_gram1_run box30204_12_gram1_left_eq box30204_12_gram1_right_eq box30204_12_gram2_checked box30204_12_gram7_checked

def box30204_12_gram0 : Tree 12 := .split 8 0xa8949864439798a682a642a66194a072 3 4 (80599657819584) box30204_12_gram1 box30204_12_gram20
private theorem box30204_12_gram0_checked : box30204_12_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_12_start = true :=
  Tree.checkToFrom_split_eq box30204_12_gram0_run box30204_12_gram0_left_eq box30204_12_gram0_right_eq box30204_12_gram1_checked box30204_12_gram20_checked

def box30204_12 : CoherenceTree 12 := .box box30204_12_gram0

theorem box30204_12_checked : box30204_12.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30204_12_gram0)
    box30204_12_start_eq box30204_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
