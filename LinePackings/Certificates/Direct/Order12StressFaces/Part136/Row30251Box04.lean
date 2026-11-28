module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.box30251_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.box30251_4_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.box30251_4_gram60

/-! # Gram checks for row 30251 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30251_4_gram1 : Tree 12 := .split 2 0xa0522150 3 5 (-111770001300544) box30251_4_gram2 box30251_4_gram7
private theorem box30251_4_gram1_checked : box30251_4_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram1_run box30251_4_gram1_left_eq box30251_4_gram1_right_eq box30251_4_gram2_checked box30251_4_gram7_checked

def box30251_4_gram0 : Tree 12 := .split 8 0xa6526582a8528265658276b882653180 0 5 (111770001300543) box30251_4_gram1 box30251_4_gram60
private theorem box30251_4_gram0_checked : box30251_4_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_start = true :=
  Tree.checkToFrom_split_eq box30251_4_gram0_run box30251_4_gram0_left_eq box30251_4_gram0_right_eq box30251_4_gram1_checked box30251_4_gram60_checked

def box30251_4 : CoherenceTree 12 := .box box30251_4_gram0

theorem box30251_4_checked : box30251_4.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30251_4_gram0)
    box30251_4_start_eq box30251_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
