module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.box27758_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.box27758_0_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.box27758_0_gram36

/-! # Gram checks for row 27758 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_0_gram18 : Tree 12 := .split 0 0x0 1 9 (124298901499677) box27758_0_gram19 box27758_0_gram36
private theorem box27758_0_gram18_checked : box27758_0_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram18_run box27758_0_gram18_left_eq box27758_0_gram18_right_eq box27758_0_gram19_checked box27758_0_gram36_checked

def box27758_0_gram0 : Tree 12 := .split 6 0x213032102130b39891538531 4 6 (-111320701832466) box27758_0_gram1 box27758_0_gram18
private theorem box27758_0_gram0_checked : box27758_0_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_start = true :=
  Tree.checkToFrom_split_eq box27758_0_gram0_run box27758_0_gram0_left_eq box27758_0_gram0_right_eq box27758_0_gram1_checked box27758_0_gram18_checked

def box27758_0 : CoherenceTree 12 := .box box27758_0_gram0

theorem box27758_0_checked : box27758_0.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27758_0_gram0)
    box27758_0_start_eq box27758_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
