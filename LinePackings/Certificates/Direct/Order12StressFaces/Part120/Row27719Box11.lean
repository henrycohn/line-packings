module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.box27719_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.box27719_11_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.box27719_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.box27719_11_gram46

/-! # Gram checks for row 27719 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27719_11_gram9 : Tree 12 := .split 1 0xa165 0 6 (162539828117554) box27719_11_gram10 box27719_11_gram23
private theorem box27719_11_gram9_checked : box27719_11_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram9_run box27719_11_gram9_left_eq box27719_11_gram9_right_eq box27719_11_gram10_checked box27719_11_gram23_checked

def box27719_11_gram8 : Tree 12 := .split 0 0x0 1 6 (118922601472234) box27719_11_gram9 box27719_11_gram46
private theorem box27719_11_gram8_checked : box27719_11_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram8_run box27719_11_gram8_left_eq box27719_11_gram8_right_eq box27719_11_gram9_checked box27719_11_gram46_checked

def box27719_11_gram0 : Tree 12 := .split 3 0x63a5a953b041 0 6 (116858542213402) box27719_11_gram1 box27719_11_gram8
private theorem box27719_11_gram0_checked : box27719_11_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_start = true :=
  Tree.checkToFrom_split_eq box27719_11_gram0_run box27719_11_gram0_left_eq box27719_11_gram0_right_eq box27719_11_gram1_checked box27719_11_gram8_checked

def box27719_11 : CoherenceTree 12 := .box box27719_11_gram0

theorem box27719_11_checked : box27719_11.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27719_11_gram0)
    box27719_11_start_eq box27719_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
