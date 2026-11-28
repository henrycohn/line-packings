module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box07.box27923_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box07.box27923_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box07.box27923_7_gram26

/-! # Gram checks for row 27923 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_7_gram2 : Tree 12 := .split 0 0x0 3 7 (116139792878994) box27923_7_gram3 box27923_7_gram26
private theorem box27923_7_gram2_checked : box27923_7_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_7_gram2_run box27923_7_gram2_left_eq box27923_7_gram2_right_eq box27923_7_gram3_checked box27923_7_gram26_checked

def box27923_7_gram0 : Tree 12 := .split 3 0x3210b1522150 1 7 (-113944985933378) box27923_7_gram1 box27923_7_gram2
private theorem box27923_7_gram0_checked : box27923_7_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_start = true :=
  Tree.checkToFrom_split_eq box27923_7_gram0_run box27923_7_gram0_left_eq box27923_7_gram0_right_eq box27923_7_gram1_checked box27923_7_gram2_checked

def box27923_7 : CoherenceTree 12 := .box box27923_7_gram0

theorem box27923_7_checked : box27923_7.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27923_7_gram0)
    box27923_7_start_eq box27923_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
