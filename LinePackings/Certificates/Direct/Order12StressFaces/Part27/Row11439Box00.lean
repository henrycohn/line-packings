module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.box11439_0_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.box11439_0_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.box11439_0_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.box11439_0_gram54

/-! # Gram checks for row 11439 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_0_gram2 : Tree 12 := .split 0 0x0 3 5 (-104283252478444) box11439_0_gram3 box11439_0_gram12
private theorem box11439_0_gram2_checked : box11439_0_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram2_run box11439_0_gram2_left_eq box11439_0_gram2_right_eq box11439_0_gram3_checked box11439_0_gram12_checked

def box11439_0_gram1 : Tree 12 := .split 0 0x0 3 10 (-108883598559678) box11439_0_gram2 box11439_0_gram39
private theorem box11439_0_gram1_checked : box11439_0_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram1_run box11439_0_gram1_left_eq box11439_0_gram1_right_eq box11439_0_gram2_checked box11439_0_gram39_checked

def box11439_0_gram0 : Tree 12 := .split 5 0x21306372617240313270 0 5 (108883598559678) box11439_0_gram1 box11439_0_gram54
private theorem box11439_0_gram0_checked : box11439_0_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_start = true :=
  Tree.checkToFrom_split_eq box11439_0_gram0_run box11439_0_gram0_left_eq box11439_0_gram0_right_eq box11439_0_gram1_checked box11439_0_gram54_checked

def box11439_0 : CoherenceTree 12 := .box box11439_0_gram0

theorem box11439_0_checked : box11439_0.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11439_0_gram0)
    box11439_0_start_eq box11439_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
