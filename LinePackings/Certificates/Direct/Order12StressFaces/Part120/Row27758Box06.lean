module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.box27758_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.box27758_6_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.box27758_6_gram54

/-! # Gram checks for row 27758 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_6_gram22 : Tree 12 := .split 0 0x0 1 9 (128094201590957) box27758_6_gram23 box27758_6_gram54
private theorem box27758_6_gram22_checked : box27758_6_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram22_run box27758_6_gram22_left_eq box27758_6_gram22_right_eq box27758_6_gram23_checked box27758_6_gram54_checked

def box27758_6_gram0 : Tree 12 := .split 3 0xb39891538531 4 6 (-115447380884958) box27758_6_gram1 box27758_6_gram22
private theorem box27758_6_gram0_checked : box27758_6_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_start = true :=
  Tree.checkToFrom_split_eq box27758_6_gram0_run box27758_6_gram0_left_eq box27758_6_gram0_right_eq box27758_6_gram1_checked box27758_6_gram22_checked

def box27758_6 : CoherenceTree 12 := .box box27758_6_gram0

theorem box27758_6_checked : box27758_6.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27758_6_gram0)
    box27758_6_start_eq box27758_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
