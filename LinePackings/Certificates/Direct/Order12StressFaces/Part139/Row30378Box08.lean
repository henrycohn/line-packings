module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.box30378_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.box30378_8_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.box30378_8_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.box30378_8_gram28

/-! # Gram checks for row 30378 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_8_gram11 : Tree 12 := .split 9 0x96baa697908696ba96b798a7a38797837083 7 11 (55743935443884) box30378_8_gram12 box30378_8_gram27
private theorem box30378_8_gram11_checked : box30378_8_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box30378_8_gram11_run box30378_8_gram11_left_eq box30378_8_gram11_right_eq box30378_8_gram12_checked box30378_8_gram27_checked

def box30378_8_gram10 : Tree 12 := .split 1 0x98b7 7 8 (165994661421492) box30378_8_gram11 box30378_8_gram28
private theorem box30378_8_gram10_checked : box30378_8_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_8_gram10_run box30378_8_gram10_left_eq box30378_8_gram10_right_eq box30378_8_gram11_checked box30378_8_gram28_checked

def box30378_8_gram0 : Tree 12 := .split 13 0x6130b7a9a9b796b721536380326075b9b7a9a9b7b796b2866082 7 8 (124876516542077) box30378_8_gram1 box30378_8_gram10
private theorem box30378_8_gram0_checked : box30378_8_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_start = true :=
  Tree.checkToFrom_split_eq box30378_8_gram0_run box30378_8_gram0_left_eq box30378_8_gram0_right_eq box30378_8_gram1_checked box30378_8_gram10_checked

def box30378_8 : CoherenceTree 12 := .box box30378_8_gram0

theorem box30378_8_checked : box30378_8.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30378_8_gram0)
    box30378_8_start_eq box30378_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
