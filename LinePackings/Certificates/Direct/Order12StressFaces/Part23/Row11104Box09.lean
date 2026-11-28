module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.box11104_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.box11104_9_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.box11104_9_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.box11104_9_gram52

/-! # Gram checks for row 11104 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_9_gram2 : Tree 12 := .split 2 0x32102140 3 6 (67926419336749) box11104_9_gram3 box11104_9_gram24
private theorem box11104_9_gram2_checked : box11104_9_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram2_run box11104_9_gram2_left_eq box11104_9_gram2_right_eq box11104_9_gram3_checked box11104_9_gram24_checked

def box11104_9_gram1 : Tree 12 := .split 0 0x0 3 4 (103172542534525) box11104_9_gram2 box11104_9_gram51
private theorem box11104_9_gram1_checked : box11104_9_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram1_run box11104_9_gram1_left_eq box11104_9_gram1_right_eq box11104_9_gram2_checked box11104_9_gram51_checked

def box11104_9_gram0 : Tree 12 := .split 3 0xa197a7b95142 3 6 (112535431811584) box11104_9_gram1 box11104_9_gram52
private theorem box11104_9_gram0_checked : box11104_9_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_start = true :=
  Tree.checkToFrom_split_eq box11104_9_gram0_run box11104_9_gram0_left_eq box11104_9_gram0_right_eq box11104_9_gram1_checked box11104_9_gram52_checked

def box11104_9 : CoherenceTree 12 := .box box11104_9_gram0

theorem box11104_9_checked : box11104_9.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11104_9_gram0)
    box11104_9_start_eq box11104_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
