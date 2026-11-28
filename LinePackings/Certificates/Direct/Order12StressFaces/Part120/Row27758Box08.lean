module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.box27758_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.box27758_8_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.box27758_8_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.box27758_8_gram64

/-! # Gram checks for row 27758 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_8_gram29 : Tree 12 := .split 0 0x0 4 6 (-71693881273669) box27758_8_gram30 box27758_8_gram45
private theorem box27758_8_gram29_checked : box27758_8_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram29_run box27758_8_gram29_left_eq box27758_8_gram29_right_eq box27758_8_gram30_checked box27758_8_gram45_checked

def box27758_8_gram28 : Tree 12 := .split 0 0x0 1 9 (129366020148848) box27758_8_gram29 box27758_8_gram64
private theorem box27758_8_gram28_checked : box27758_8_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram28_run box27758_8_gram28_left_eq box27758_8_gram28_right_eq box27758_8_gram29_checked box27758_8_gram64_checked

def box27758_8_gram0 : Tree 12 := .split 3 0xb39891538531 4 6 (-116833522949415) box27758_8_gram1 box27758_8_gram28
private theorem box27758_8_gram0_checked : box27758_8_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_start = true :=
  Tree.checkToFrom_split_eq box27758_8_gram0_run box27758_8_gram0_left_eq box27758_8_gram0_right_eq box27758_8_gram1_checked box27758_8_gram28_checked

def box27758_8 : CoherenceTree 12 := .box box27758_8_gram0

theorem box27758_8_checked : box27758_8.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27758_8_gram0)
    box27758_8_start_eq box27758_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
