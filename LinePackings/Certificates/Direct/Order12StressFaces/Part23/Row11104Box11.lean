module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.box11104_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.box11104_11_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.box11104_11_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.box11104_11_gram62

/-! # Gram checks for row 11104 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_11_gram2 : Tree 12 := .split 0 0x0 3 6 (68749561428377) box11104_11_gram3 box11104_11_gram28
private theorem box11104_11_gram2_checked : box11104_11_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram2_run box11104_11_gram2_left_eq box11104_11_gram2_right_eq box11104_11_gram3_checked box11104_11_gram28_checked

def box11104_11_gram1 : Tree 12 := .split 0 0x0 3 4 (104143206257738) box11104_11_gram2 box11104_11_gram61
private theorem box11104_11_gram1_checked : box11104_11_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram1_run box11104_11_gram1_left_eq box11104_11_gram1_right_eq box11104_11_gram2_checked box11104_11_gram61_checked

def box11104_11_gram0 : Tree 12 := .split 4 0xa197a7b95142a042 3 6 (112003152451657) box11104_11_gram1 box11104_11_gram62
private theorem box11104_11_gram0_checked : box11104_11_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_start = true :=
  Tree.checkToFrom_split_eq box11104_11_gram0_run box11104_11_gram0_left_eq box11104_11_gram0_right_eq box11104_11_gram1_checked box11104_11_gram62_checked

def box11104_11 : CoherenceTree 12 := .box box11104_11_gram0

theorem box11104_11_checked : box11104_11.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11104_11_gram0)
    box11104_11_start_eq box11104_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
