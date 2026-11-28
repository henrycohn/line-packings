module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.box27758_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.box27758_10_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.box27758_10_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.box27758_10_gram78

/-! # Gram checks for row 27758 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_10_gram29 : Tree 12 := .split 0 0x0 4 6 (-73411554828950) box27758_10_gram30 box27758_10_gram49
private theorem box27758_10_gram29_checked : box27758_10_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram29_run box27758_10_gram29_left_eq box27758_10_gram29_right_eq box27758_10_gram30_checked box27758_10_gram49_checked

def box27758_10_gram28 : Tree 12 := .split 0 0x0 1 9 (130641247215582) box27758_10_gram29 box27758_10_gram78
private theorem box27758_10_gram28_checked : box27758_10_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram28_run box27758_10_gram28_left_eq box27758_10_gram28_right_eq box27758_10_gram29_checked box27758_10_gram78_checked

def box27758_10_gram0 : Tree 12 := .split 4 0x3210b39885319140 4 6 (-118224929257558) box27758_10_gram1 box27758_10_gram28
private theorem box27758_10_gram0_checked : box27758_10_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_start = true :=
  Tree.checkToFrom_split_eq box27758_10_gram0_run box27758_10_gram0_left_eq box27758_10_gram0_right_eq box27758_10_gram1_checked box27758_10_gram28_checked

def box27758_10 : CoherenceTree 12 := .box box27758_10_gram0

theorem box27758_10_checked : box27758_10.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27758_10_gram0)
    box27758_10_start_eq box27758_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
