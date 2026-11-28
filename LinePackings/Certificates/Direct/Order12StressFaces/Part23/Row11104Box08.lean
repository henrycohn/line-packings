module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.box11104_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.box11104_8_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.box11104_8_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.box11104_8_gram44

/-! # Gram checks for row 11104 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_8_gram2 : Tree 12 := .split 2 0x32102140 3 6 (67512212480119) box11104_8_gram3 box11104_8_gram20
private theorem box11104_8_gram2_checked : box11104_8_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram2_run box11104_8_gram2_left_eq box11104_8_gram2_right_eq box11104_8_gram3_checked box11104_8_gram20_checked

def box11104_8_gram1 : Tree 12 := .split 0 0x0 3 4 (102681399283098) box11104_8_gram2 box11104_8_gram43
private theorem box11104_8_gram1_checked : box11104_8_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram1_run box11104_8_gram1_left_eq box11104_8_gram1_right_eq box11104_8_gram2_checked box11104_8_gram43_checked

def box11104_8_gram0 : Tree 12 := .split 3 0xa197a7b95142 3 6 (112793390562147) box11104_8_gram1 box11104_8_gram44
private theorem box11104_8_gram0_checked : box11104_8_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_start = true :=
  Tree.checkToFrom_split_eq box11104_8_gram0_run box11104_8_gram0_left_eq box11104_8_gram0_right_eq box11104_8_gram1_checked box11104_8_gram44_checked

def box11104_8 : CoherenceTree 12 := .box box11104_8_gram0

theorem box11104_8_checked : box11104_8.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11104_8_gram0)
    box11104_8_start_eq box11104_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
