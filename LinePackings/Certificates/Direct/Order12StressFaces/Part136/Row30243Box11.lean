module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box11.box30243_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box11.box30243_11_gram28

/-! # Gram checks for row 30243 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30243_11_gram0 : Tree 12 := .split 5 0x61532153605343813180 3 4 (66989040883791) box30243_11_gram1 box30243_11_gram28
private theorem box30243_11_gram0_checked : box30243_11_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_start = true :=
  Tree.checkToFrom_split_eq box30243_11_gram0_run box30243_11_gram0_left_eq box30243_11_gram0_right_eq box30243_11_gram1_checked box30243_11_gram28_checked

def box30243_11 : CoherenceTree 12 := .box box30243_11_gram0

theorem box30243_11_checked : box30243_11.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30243_11_gram0)
    box30243_11_start_eq box30243_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
