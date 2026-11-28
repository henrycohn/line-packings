module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box11.box30499_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box11.box30499_11_gram8

/-! # Gram checks for row 30499 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30499_11_gram0 : Tree 12 := .split 19 0x63a7a37232a786a2a3823260607270a2a08282a0a07265b742a7549770a63286a0828762a062 5 10 (80247028800549) box30499_11_gram1 box30499_11_gram8
private theorem box30499_11_gram0_checked : box30499_11_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_11_start = true :=
  Tree.checkToFrom_split_eq box30499_11_gram0_run box30499_11_gram0_left_eq box30499_11_gram0_right_eq box30499_11_gram1_checked box30499_11_gram8_checked

def box30499_11 : CoherenceTree 12 := .box box30499_11_gram0

theorem box30499_11_checked : box30499_11.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30499_11_gram0)
    box30499_11_start_eq box30499_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
