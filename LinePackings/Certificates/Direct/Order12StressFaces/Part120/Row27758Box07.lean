module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.box27758_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.box27758_7_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.box27758_7_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.box27758_7_gram58

/-! # Gram checks for row 27758 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_7_gram23 : Tree 12 := .split 0 0x0 4 6 (-70838004121503) box27758_7_gram24 box27758_7_gram39
private theorem box27758_7_gram23_checked : box27758_7_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram23_run box27758_7_gram23_left_eq box27758_7_gram23_right_eq box27758_7_gram24_checked box27758_7_gram39_checked

def box27758_7_gram22 : Tree 12 := .split 0 0x0 1 9 (128729686645062) box27758_7_gram23 box27758_7_gram58
private theorem box27758_7_gram22_checked : box27758_7_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram22_run box27758_7_gram22_left_eq box27758_7_gram22_right_eq box27758_7_gram23_checked box27758_7_gram58_checked

def box27758_7_gram0 : Tree 12 := .split 3 0xb39891538531 4 6 (-116139792878994) box27758_7_gram1 box27758_7_gram22
private theorem box27758_7_gram0_checked : box27758_7_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_start = true :=
  Tree.checkToFrom_split_eq box27758_7_gram0_run box27758_7_gram0_left_eq box27758_7_gram0_right_eq box27758_7_gram1_checked box27758_7_gram22_checked

def box27758_7 : CoherenceTree 12 := .box box27758_7_gram0

theorem box27758_7_checked : box27758_7.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27758_7_gram0)
    box27758_7_start_eq box27758_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
