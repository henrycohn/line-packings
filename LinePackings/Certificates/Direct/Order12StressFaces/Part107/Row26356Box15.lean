module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box15.box26356_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box15.box26356_15_gram8

/-! # Gram checks for row 26356 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26356_15_gram0 : Tree 12 := .split 9 0x86b4b5a454935093b1439043546152618531 0 7 (119787614801520) box26356_15_gram1 box26356_15_gram8
private theorem box26356_15_gram0_checked : box26356_15_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_start = true :=
  Tree.checkToFrom_split_eq box26356_15_gram0_run box26356_15_gram0_left_eq box26356_15_gram0_right_eq box26356_15_gram1_checked box26356_15_gram8_checked

def box26356_15 : CoherenceTree 12 := .box box26356_15_gram0

theorem box26356_15_checked : box26356_15.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26356_15_gram0)
    box26356_15_start_eq box26356_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
