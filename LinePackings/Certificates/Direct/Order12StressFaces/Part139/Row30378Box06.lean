module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06.box30378_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06.box30378_6_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06.box30378_6_gram24

/-! # Gram checks for row 30378 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_6_gram8 : Tree 12 := .split 1 0x98b7 7 8 (164221813060231) box30378_6_gram9 box30378_6_gram24
private theorem box30378_6_gram8_checked : box30378_6_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_6_gram8_run box30378_6_gram8_left_eq box30378_6_gram8_right_eq box30378_6_gram9_checked box30378_6_gram24_checked

def box30378_6_gram0 : Tree 12 := .split 8 0xb7a9a9b73260b7a9a9b7b796b2866082 7 8 (122069691633419) box30378_6_gram1 box30378_6_gram8
private theorem box30378_6_gram0_checked : box30378_6_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_start = true :=
  Tree.checkToFrom_split_eq box30378_6_gram0_run box30378_6_gram0_left_eq box30378_6_gram0_right_eq box30378_6_gram1_checked box30378_6_gram8_checked

def box30378_6 : CoherenceTree 12 := .box box30378_6_gram0

theorem box30378_6_checked : box30378_6.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30378_6_gram0)
    box30378_6_start_eq box30378_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
