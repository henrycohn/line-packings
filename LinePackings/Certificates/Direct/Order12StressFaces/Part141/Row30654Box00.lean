module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.box30654_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.box30654_0_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.box30654_0_gram56

/-! # Gram checks for row 30654 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_0_gram1 : Tree 12 := .split 0 0x0 6 8 (-108883598559678) box30654_0_gram2 box30654_0_gram17
private theorem box30654_0_gram1_checked : box30654_0_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram1_run box30654_0_gram1_left_eq box30654_0_gram1_right_eq box30654_0_gram2_checked box30654_0_gram17_checked

def box30654_0_gram0 : Tree 12 := .split 0 0x0 6 7 (108883598559678) box30654_0_gram1 box30654_0_gram56
private theorem box30654_0_gram0_checked : box30654_0_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_start = true :=
  Tree.checkToFrom_split_eq box30654_0_gram0_run box30654_0_gram0_left_eq box30654_0_gram0_right_eq box30654_0_gram1_checked box30654_0_gram56_checked

def box30654_0 : CoherenceTree 12 := .box box30654_0_gram0

theorem box30654_0_checked : box30654_0.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30654_0_gram0)
    box30654_0_start_eq box30654_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
