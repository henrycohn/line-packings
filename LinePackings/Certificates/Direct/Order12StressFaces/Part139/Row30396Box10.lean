module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box10.box30396_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box10.box30396_10_gram18

/-! # Gram checks for row 30396 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30396_10_gram0 : Tree 12 := .split 7 0x6032326075b9b6977263a0637063 0 6 (70041860138305) box30396_10_gram1 box30396_10_gram18
private theorem box30396_10_gram0_checked : box30396_10_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_10_start = true :=
  Tree.checkToFrom_split_eq box30396_10_gram0_run box30396_10_gram0_left_eq box30396_10_gram0_right_eq box30396_10_gram1_checked box30396_10_gram18_checked

def box30396_10 : CoherenceTree 12 := .box box30396_10_gram0

theorem box30396_10_checked : box30396_10.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30396_10_gram0)
    box30396_10_start_eq box30396_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
