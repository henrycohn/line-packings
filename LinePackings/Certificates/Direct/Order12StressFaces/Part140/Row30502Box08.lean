module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box08.box30502_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box08.box30502_8_gram22

/-! # Gram checks for row 30502 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30502_8_gram0 : Tree 12 := .split 5 0x92767692b68250612160 2 3 (113305408813951) box30502_8_gram1 box30502_8_gram22
private theorem box30502_8_gram0_checked : box30502_8_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_start = true :=
  Tree.checkToFrom_split_eq box30502_8_gram0_run box30502_8_gram0_left_eq box30502_8_gram0_right_eq box30502_8_gram1_checked box30502_8_gram22_checked

def box30502_8 : CoherenceTree 12 := .box box30502_8_gram0

theorem box30502_8_checked : box30502_8.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30502_8_gram0)
    box30502_8_start_eq box30502_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
