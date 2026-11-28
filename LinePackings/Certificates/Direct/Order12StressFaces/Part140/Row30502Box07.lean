module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box07.box30502_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box07.box30502_7_gram22

/-! # Gram checks for row 30502 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30502_7_gram0 : Tree 12 := .split 4 0x9276769250612160 2 3 (113188284582429) box30502_7_gram1 box30502_7_gram22
private theorem box30502_7_gram0_checked : box30502_7_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_start = true :=
  Tree.checkToFrom_split_eq box30502_7_gram0_run box30502_7_gram0_left_eq box30502_7_gram0_right_eq box30502_7_gram1_checked box30502_7_gram22_checked

def box30502_7 : CoherenceTree 12 := .box box30502_7_gram0

theorem box30502_7_checked : box30502_7.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30502_7_gram0)
    box30502_7_start_eq box30502_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
