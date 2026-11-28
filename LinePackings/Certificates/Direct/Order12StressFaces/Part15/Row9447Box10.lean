module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box10.box9447_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box10.box9447_10_gram24

/-! # Gram checks for row 9447 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box9447_10_gram0 : Tree 12 := .split 11 0x40314310403196b8b498a3768763b263436160313260 7 8 (117249782644779) box9447_10_gram1 box9447_10_gram24
private theorem box9447_10_gram0_checked : box9447_10_gram0.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_start = true :=
  Tree.checkToFrom_split_eq box9447_10_gram0_run box9447_10_gram0_left_eq box9447_10_gram0_right_eq box9447_10_gram1_checked box9447_10_gram24_checked

def box9447_10 : CoherenceTree 12 := .box box9447_10_gram0

theorem box9447_10_checked : box9447_10.withAngles row9447Pattern row9447Orientation.signs row9447Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9447Pattern) (s := row9447Orientation.signs) (cuts := row9447Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box9447_10_gram0)
    box9447_10_start_eq box9447_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
