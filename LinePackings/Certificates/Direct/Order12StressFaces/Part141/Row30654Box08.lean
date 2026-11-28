module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.box30654_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.box30654_8_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.box30654_8_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.box30654_8_gram48

/-! # Gram checks for row 30654 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30654_8_gram7 : Tree 12 := .split 0 0x0 6 7 (68451477373796) box30654_8_gram8 box30654_8_gram13
private theorem box30654_8_gram7_checked : box30654_8_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram7_run box30654_8_gram7_left_eq box30654_8_gram7_right_eq box30654_8_gram8_checked box30654_8_gram13_checked

def box30654_8_gram1 : Tree 12 := .split 0 0x0 6 8 (-114671920349500) box30654_8_gram2 box30654_8_gram7
private theorem box30654_8_gram1_checked : box30654_8_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_8_gram1_run box30654_8_gram1_left_eq box30654_8_gram1_right_eq box30654_8_gram2_checked box30654_8_gram7_checked

def box30654_8_gram0 : Tree 12 := .split 1 0xa384 6 7 (114671920349500) box30654_8_gram1 box30654_8_gram48
private theorem box30654_8_gram0_checked : box30654_8_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_start = true :=
  Tree.checkToFrom_split_eq box30654_8_gram0_run box30654_8_gram0_left_eq box30654_8_gram0_right_eq box30654_8_gram1_checked box30654_8_gram48_checked

def box30654_8 : CoherenceTree 12 := .box box30654_8_gram0

theorem box30654_8_checked : box30654_8.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30654_8_gram0)
    box30654_8_start_eq box30654_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
