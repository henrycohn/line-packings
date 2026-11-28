module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.box11104_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.box11104_10_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.box11104_10_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.box11104_10_gram60

/-! # Gram checks for row 11104 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_10_gram2 : Tree 12 := .split 0 0x0 3 6 (68338879978965) box11104_10_gram3 box11104_10_gram26
private theorem box11104_10_gram2_checked : box11104_10_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram2_run box11104_10_gram2_left_eq box11104_10_gram2_right_eq box11104_10_gram3_checked box11104_10_gram26_checked

def box11104_10_gram1 : Tree 12 := .split 0 0x0 3 4 (103659857800506) box11104_10_gram2 box11104_10_gram59
private theorem box11104_10_gram1_checked : box11104_10_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram1_run box11104_10_gram1_left_eq box11104_10_gram1_right_eq box11104_10_gram2_checked box11104_10_gram59_checked

def box11104_10_gram0 : Tree 12 := .split 5 0xa197a7b95142a0427261 3 6 (112272041093680) box11104_10_gram1 box11104_10_gram60
private theorem box11104_10_gram0_checked : box11104_10_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_start = true :=
  Tree.checkToFrom_split_eq box11104_10_gram0_run box11104_10_gram0_left_eq box11104_10_gram0_right_eq box11104_10_gram1_checked box11104_10_gram60_checked

def box11104_10 : CoherenceTree 12 := .box box11104_10_gram0

theorem box11104_10_checked : box11104_10.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11104_10_gram0)
    box11104_10_start_eq box11104_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
