module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box08.box30373_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box08.box30373_8_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box08.box30373_8_gram24

/-! # Gram checks for row 30373 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_8_gram8 : Tree 12 := .split 0 0x0 0 5 (103801037745386) box30373_8_gram9 box30373_8_gram24
private theorem box30373_8_gram8_checked : box30373_8_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram8_run box30373_8_gram8_left_eq box30373_8_gram8_right_eq box30373_8_gram9_checked box30373_8_gram24_checked

def box30373_8_gram0 : Tree 12 := .split 3 0x95739273a072 0 9 (122888441299331) box30373_8_gram1 box30373_8_gram8
private theorem box30373_8_gram0_checked : box30373_8_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_start = true :=
  Tree.checkToFrom_split_eq box30373_8_gram0_run box30373_8_gram0_left_eq box30373_8_gram0_right_eq box30373_8_gram1_checked box30373_8_gram8_checked

def box30373_8 : CoherenceTree 12 := .box box30373_8_gram0

theorem box30373_8_checked : box30373_8.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30373_8_gram0)
    box30373_8_start_eq box30373_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
