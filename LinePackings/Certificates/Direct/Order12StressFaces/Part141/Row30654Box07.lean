module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.box30654_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.box30654_7_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.box30654_7_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.box30654_7_gram50

/-! # Gram checks for row 30654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_7_gram7 : Tree 12 := .split 0 0x0 6 7 (67545793703079) box30654_7_gram8 box30654_7_gram13
private theorem box30654_7_gram7_checked : box30654_7_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram7_run box30654_7_gram7_left_eq box30654_7_gram7_right_eq box30654_7_gram8_checked box30654_7_gram13_checked

def box30654_7_gram1 : Tree 12 := .split 0 0x0 6 8 (-113944985933378) box30654_7_gram2 box30654_7_gram7
private theorem box30654_7_gram1_checked : box30654_7_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram1_run box30654_7_gram1_left_eq box30654_7_gram1_right_eq box30654_7_gram2_checked box30654_7_gram7_checked

def box30654_7_gram0 : Tree 12 := .split 1 0xa384 6 7 (113944985933378) box30654_7_gram1 box30654_7_gram50
private theorem box30654_7_gram0_checked : box30654_7_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_start = true :=
  Tree.checkToFrom_split_eq box30654_7_gram0_run box30654_7_gram0_left_eq box30654_7_gram0_right_eq box30654_7_gram1_checked box30654_7_gram50_checked

def box30654_7 : CoherenceTree 12 := .box box30654_7_gram0

theorem box30654_7_checked : box30654_7.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30654_7_gram0)
    box30654_7_start_eq box30654_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
