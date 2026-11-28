module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.box13175_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.box13175_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.box13175_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.box13175_15_gram28

/-! # Gram checks for row 13175 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13175_15_gram3 : Tree 12 := .split 0 0x0 3 4 (69048030171079) box13175_15_gram4 box13175_15_gram19
private theorem box13175_15_gram3_checked : box13175_15_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_15_gram3_run box13175_15_gram3_left_eq box13175_15_gram3_right_eq box13175_15_gram4_checked box13175_15_gram19_checked

def box13175_15_gram2 : Tree 12 := .split 0 0x0 3 4 (108219688388556) box13175_15_gram3 box13175_15_gram28
private theorem box13175_15_gram2_checked : box13175_15_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_15_gram2_run box13175_15_gram2_left_eq box13175_15_gram2_right_eq box13175_15_gram3_checked box13175_15_gram28_checked

def box13175_15_gram0 : Tree 12 := .split 1 0xa072 4 7 (-121026253692931) box13175_15_gram1 box13175_15_gram2
private theorem box13175_15_gram0_checked : box13175_15_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_start = true :=
  Tree.checkToFrom_split_eq box13175_15_gram0_run box13175_15_gram0_left_eq box13175_15_gram0_right_eq box13175_15_gram1_checked box13175_15_gram2_checked

def box13175_15 : CoherenceTree 12 := .box box13175_15_gram0

theorem box13175_15_checked : box13175_15.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13175_15_gram0)
    box13175_15_start_eq box13175_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
