module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.box27758_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.box27758_3_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.box27758_3_gram46

/-! # Gram checks for row 27758 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_3_gram20 : Tree 12 := .split 0 0x0 1 9 (126192800193955) box27758_3_gram21 box27758_3_gram46
private theorem box27758_3_gram20_checked : box27758_3_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram20_run box27758_3_gram20_left_eq box27758_3_gram20_right_eq box27758_3_gram21_checked box27758_3_gram46_checked

def box27758_3_gram0 : Tree 12 := .split 10 0x213032102130321021303210b398915385312130 4 6 (-113378073571005) box27758_3_gram1 box27758_3_gram20
private theorem box27758_3_gram0_checked : box27758_3_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_start = true :=
  Tree.checkToFrom_split_eq box27758_3_gram0_run box27758_3_gram0_left_eq box27758_3_gram0_right_eq box27758_3_gram1_checked box27758_3_gram20_checked

def box27758_3 : CoherenceTree 12 := .box box27758_3_gram0

theorem box27758_3_checked : box27758_3.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27758_3_gram0)
    box27758_3_start_eq box27758_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
