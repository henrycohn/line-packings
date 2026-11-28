module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.box11104_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.box11104_7_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.box11104_7_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.box11104_7_gram40

/-! # Gram checks for row 11104 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_7_gram2 : Tree 12 := .split 1 0x3210 3 6 (67096291254718) box11104_7_gram3 box11104_7_gram18
private theorem box11104_7_gram2_checked : box11104_7_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram2_run box11104_7_gram2_left_eq box11104_7_gram2_right_eq box11104_7_gram3_checked box11104_7_gram18_checked

def box11104_7_gram1 : Tree 12 := .split 0 0x0 3 4 (102186561241324) box11104_7_gram2 box11104_7_gram39
private theorem box11104_7_gram1_checked : box11104_7_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram1_run box11104_7_gram1_left_eq box11104_7_gram1_right_eq box11104_7_gram2_checked box11104_7_gram39_checked

def box11104_7_gram0 : Tree 12 := .split 3 0xa197a7b95142 3 6 (113045981036656) box11104_7_gram1 box11104_7_gram40
private theorem box11104_7_gram0_checked : box11104_7_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_start = true :=
  Tree.checkToFrom_split_eq box11104_7_gram0_run box11104_7_gram0_left_eq box11104_7_gram0_right_eq box11104_7_gram1_checked box11104_7_gram40_checked

def box11104_7 : CoherenceTree 12 := .box box11104_7_gram0

theorem box11104_7_checked : box11104_7.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11104_7_gram0)
    box11104_7_start_eq box11104_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
