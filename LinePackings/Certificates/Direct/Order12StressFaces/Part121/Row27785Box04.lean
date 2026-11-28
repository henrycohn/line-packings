module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.box27785_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.box27785_4_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.box27785_4_gram40

/-! # Gram checks for row 27785 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_4_gram12 : Tree 12 := .split 0 0x0 3 4 (124692501956672) box27785_4_gram13 box27785_4_gram40
private theorem box27785_4_gram12_checked : box27785_4_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram12_run box27785_4_gram12_left_eq box27785_4_gram12_right_eq box27785_4_gram13_checked box27785_4_gram40_checked

def box27785_4_gram0 : Tree 12 := .split 9 0xb27676b221303210b2767681827143902130 4 8 (-106852271053338) box27785_4_gram1 box27785_4_gram12
private theorem box27785_4_gram0_checked : box27785_4_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_start = true :=
  Tree.checkToFrom_split_eq box27785_4_gram0_run box27785_4_gram0_left_eq box27785_4_gram0_right_eq box27785_4_gram1_checked box27785_4_gram12_checked

def box27785_4 : CoherenceTree 12 := .box box27785_4_gram0

theorem box27785_4_checked : box27785_4.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27785_4_gram0)
    box27785_4_start_eq box27785_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
