module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box07.box30612_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box07.box30612_7_gram16

/-! # Gram checks for row 30612 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30612_7_gram0 : Tree 12 := .split 7 0x95b7a2b7a2974061403131603140 8 10 (-115280204358798) box30612_7_gram1 box30612_7_gram16
private theorem box30612_7_gram0_checked : box30612_7_gram0.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_start = true :=
  Tree.checkToFrom_split_eq box30612_7_gram0_run box30612_7_gram0_left_eq box30612_7_gram0_right_eq box30612_7_gram1_checked box30612_7_gram16_checked

def box30612_7 : CoherenceTree 12 := .box box30612_7_gram0

theorem box30612_7_checked : box30612_7.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30612Pattern) (s := row30612Orientation.signs) (cuts := row30612Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30612_7_gram0)
    box30612_7_start_eq box30612_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
