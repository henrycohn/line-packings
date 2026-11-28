module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.box27758_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.box27758_11_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.box27758_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.box27758_11_gram88

/-! # Gram checks for row 27758 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_11_gram35 : Tree 12 := .split 0 0x0 4 6 (-74273345197499) box27758_11_gram36 box27758_11_gram55
private theorem box27758_11_gram35_checked : box27758_11_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram35_run box27758_11_gram35_left_eq box27758_11_gram35_right_eq box27758_11_gram36_checked box27758_11_gram55_checked

def box27758_11_gram34 : Tree 12 := .split 0 0x0 1 9 (131280148111517) box27758_11_gram35 box27758_11_gram88
private theorem box27758_11_gram34_checked : box27758_11_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram34_run box27758_11_gram34_left_eq box27758_11_gram34_right_eq box27758_11_gram35_checked box27758_11_gram88_checked

def box27758_11_gram0 : Tree 12 := .split 3 0xb39891538531 4 6 (-118922601472235) box27758_11_gram1 box27758_11_gram34
private theorem box27758_11_gram0_checked : box27758_11_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_start = true :=
  Tree.checkToFrom_split_eq box27758_11_gram0_run box27758_11_gram0_left_eq box27758_11_gram0_right_eq box27758_11_gram1_checked box27758_11_gram34_checked

def box27758_11 : CoherenceTree 12 := .box box27758_11_gram0

theorem box27758_11_checked : box27758_11.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27758_11_gram0)
    box27758_11_start_eq box27758_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
