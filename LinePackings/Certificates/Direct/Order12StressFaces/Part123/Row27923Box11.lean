module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.box27923_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.box27923_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.box27923_11_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.box27923_11_gram26

/-! # Gram checks for row 27923 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_11_gram3 : Tree 12 := .split 0 0x0 3 7 (74199016706104) box27923_11_gram4 box27923_11_gram7
private theorem box27923_11_gram3_checked : box27923_11_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27923_11_gram3_run box27923_11_gram3_left_eq box27923_11_gram3_right_eq box27923_11_gram4_checked box27923_11_gram7_checked

def box27923_11_gram1 : Tree 12 := .split 0 0x0 1 7 (-113321994545382) box27923_11_gram2 box27923_11_gram3
private theorem box27923_11_gram1_checked : box27923_11_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27923_11_gram1_run box27923_11_gram1_left_eq box27923_11_gram1_right_eq box27923_11_gram2_checked box27923_11_gram3_checked

def box27923_11_gram0 : Tree 12 := .split 8 0x3210215050217190a184b1526152b052 3 7 (118773944489446) box27923_11_gram1 box27923_11_gram26
private theorem box27923_11_gram0_checked : box27923_11_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_start = true :=
  Tree.checkToFrom_split_eq box27923_11_gram0_run box27923_11_gram0_left_eq box27923_11_gram0_right_eq box27923_11_gram1_checked box27923_11_gram26_checked

def box27923_11 : CoherenceTree 12 := .box box27923_11_gram0

theorem box27923_11_checked : box27923_11.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27923_11_gram0)
    box27923_11_start_eq box27923_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
