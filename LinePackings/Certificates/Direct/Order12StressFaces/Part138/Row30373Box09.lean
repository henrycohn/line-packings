module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.box30373_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.box30373_9_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.box30373_9_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.box30373_9_gram34

/-! # Gram checks for row 30373 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_9_gram24 : Tree 12 := .split 2 0x32707053 0 9 (165718683127337) box30373_9_gram25 box30373_9_gram34
private theorem box30373_9_gram24_checked : box30373_9_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram24_run box30373_9_gram24_left_eq box30373_9_gram24_right_eq box30373_9_gram25_checked box30373_9_gram34_checked

def box30373_9_gram8 : Tree 12 := .split 0 0x0 0 5 (103616174794937) box30373_9_gram9 box30373_9_gram24
private theorem box30373_9_gram8_checked : box30373_9_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram8_run box30373_9_gram8_left_eq box30373_9_gram8_right_eq box30373_9_gram9_checked box30373_9_gram24_checked

def box30373_9_gram0 : Tree 12 := .split 3 0x95739273a072 0 9 (123955124046834) box30373_9_gram1 box30373_9_gram8
private theorem box30373_9_gram0_checked : box30373_9_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_start = true :=
  Tree.checkToFrom_split_eq box30373_9_gram0_run box30373_9_gram0_left_eq box30373_9_gram0_right_eq box30373_9_gram1_checked box30373_9_gram8_checked

def box30373_9 : CoherenceTree 12 := .box box30373_9_gram0

theorem box30373_9_checked : box30373_9.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30373_9_gram0)
    box30373_9_start_eq box30373_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
