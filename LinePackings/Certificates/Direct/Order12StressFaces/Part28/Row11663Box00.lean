module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.box11663_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.box11663_0_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.box11663_0_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.box11663_0_gram86

/-! # Gram checks for row 11663 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_0_gram29 : Tree 12 := .split 0 0x0 8 11 (-108883598559678) box11663_0_gram30 box11663_0_gram49
private theorem box11663_0_gram29_checked : box11663_0_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram29_run box11663_0_gram29_left_eq box11663_0_gram29_right_eq box11663_0_gram30_checked box11663_0_gram49_checked

def box11663_0_gram28 : Tree 12 := .split 0 0x0 3 11 (108883598559678) box11663_0_gram29 box11663_0_gram86
private theorem box11663_0_gram28_checked : box11663_0_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram28_run box11663_0_gram28_left_eq box11663_0_gram28_right_eq box11663_0_gram29_checked box11663_0_gram86_checked

def box11663_0_gram0 : Tree 12 := .split 7 0x60323260a49595a4b263b0634031 0 11 (46789105062251) box11663_0_gram1 box11663_0_gram28
private theorem box11663_0_gram0_checked : box11663_0_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_start = true :=
  Tree.checkToFrom_split_eq box11663_0_gram0_run box11663_0_gram0_left_eq box11663_0_gram0_right_eq box11663_0_gram1_checked box11663_0_gram28_checked

def box11663_0 : CoherenceTree 12 := .box box11663_0_gram0

theorem box11663_0_checked : box11663_0.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11663_0_gram0)
    box11663_0_start_eq box11663_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
