module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box13.box13218_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box13.box13218_13_gram16

/-! # Gram checks for row 13218 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13218_13_gram0 : Tree 12 := .split 12 0x213060323260613060328496829564a38763a263a0636592 1 8 (120321873988820) box13218_13_gram1 box13218_13_gram16
private theorem box13218_13_gram0_checked : box13218_13_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_start = true :=
  Tree.checkToFrom_split_eq box13218_13_gram0_run box13218_13_gram0_left_eq box13218_13_gram0_right_eq box13218_13_gram1_checked box13218_13_gram16_checked

def box13218_13 : CoherenceTree 12 := .box box13218_13_gram0

theorem box13218_13_checked : box13218_13.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13218_13_gram0)
    box13218_13_start_eq box13218_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
