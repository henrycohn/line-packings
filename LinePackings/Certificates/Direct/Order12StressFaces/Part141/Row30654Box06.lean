module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box06.box30654_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box06.box30654_6_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box06.box30654_6_gram50

/-! # Gram checks for row 30654 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_6_gram1 : Tree 12 := .split 0 0x0 6 8 (-113219021286511) box30654_6_gram2 box30654_6_gram7
private theorem box30654_6_gram1_checked : box30654_6_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram1_run box30654_6_gram1_left_eq box30654_6_gram1_right_eq box30654_6_gram2_checked box30654_6_gram7_checked

def box30654_6_gram0 : Tree 12 := .split 1 0xa384 6 7 (113219021286510) box30654_6_gram1 box30654_6_gram50
private theorem box30654_6_gram0_checked : box30654_6_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_start = true :=
  Tree.checkToFrom_split_eq box30654_6_gram0_run box30654_6_gram0_left_eq box30654_6_gram0_right_eq box30654_6_gram1_checked box30654_6_gram50_checked

def box30654_6 : CoherenceTree 12 := .box box30654_6_gram0

theorem box30654_6_checked : box30654_6.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30654_6_gram0)
    box30654_6_start_eq box30654_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
