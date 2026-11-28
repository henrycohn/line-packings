module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box13.box30204_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box13.box30204_13_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box13.box30204_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box13.box30204_13_gram28

/-! # Gram checks for row 30204 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30204_13_gram11 : Tree 12 := .split 0 0x0 3 4 (67540493803067) box30204_13_gram12 box30204_13_gram19
private theorem box30204_13_gram11_checked : box30204_13_gram11.checkToFrom row30204Orientation.signs (fun _ => false) box30204_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30204_13_gram11_run box30204_13_gram11_left_eq box30204_13_gram11_right_eq box30204_13_gram12_checked box30204_13_gram19_checked

def box30204_13_gram1 : Tree 12 := .split 1 0xa394 3 4 (54619783288281) box30204_13_gram2 box30204_13_gram11
private theorem box30204_13_gram1_checked : box30204_13_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_13_gram1_run box30204_13_gram1_left_eq box30204_13_gram1_right_eq box30204_13_gram2_checked box30204_13_gram11_checked

def box30204_13_gram0 : Tree 12 := .split 7 0x98a643a682a642a66194a864a072 3 4 (80461204317853) box30204_13_gram1 box30204_13_gram28
private theorem box30204_13_gram0_checked : box30204_13_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_13_start = true :=
  Tree.checkToFrom_split_eq box30204_13_gram0_run box30204_13_gram0_left_eq box30204_13_gram0_right_eq box30204_13_gram1_checked box30204_13_gram28_checked

def box30204_13 : CoherenceTree 12 := .box box30204_13_gram0

theorem box30204_13_checked : box30204_13.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30204_13_gram0)
    box30204_13_start_eq box30204_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
