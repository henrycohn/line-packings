module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.box30378_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.box30378_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.box30378_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.box30378_11_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.box30378_11_gram26

/-! # Gram checks for row 30378 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_11_gram12 : Tree 12 := .split 1 0x96b7 7 8 (146773064233169) box30378_11_gram13 box30378_11_gram18
private theorem box30378_11_gram12_checked : box30378_11_gram12.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box30378_11_gram12_run box30378_11_gram12_left_eq box30378_11_gram12_right_eq box30378_11_gram13_checked box30378_11_gram18_checked

def box30378_11_gram11 : Tree 12 := .split 5 0x908696b798a7a3879783 7 11 (50049143073933) box30378_11_gram12 box30378_11_gram25
private theorem box30378_11_gram11_checked : box30378_11_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box30378_11_gram11_run box30378_11_gram11_left_eq box30378_11_gram11_right_eq box30378_11_gram12_checked box30378_11_gram25_checked

def box30378_11_gram10 : Tree 12 := .split 1 0x98b7 7 8 (166051735042843) box30378_11_gram11 box30378_11_gram26
private theorem box30378_11_gram10_checked : box30378_11_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_11_gram10_run box30378_11_gram10_left_eq box30378_11_gram10_right_eq box30378_11_gram11_checked box30378_11_gram26_checked

def box30378_11_gram0 : Tree 12 := .split 11 0x96b796bab7a9a9b7a69796ba75b9b7a9a9b7b2866082 7 8 (127494393423496) box30378_11_gram1 box30378_11_gram10
private theorem box30378_11_gram0_checked : box30378_11_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_start = true :=
  Tree.checkToFrom_split_eq box30378_11_gram0_run box30378_11_gram0_left_eq box30378_11_gram0_right_eq box30378_11_gram1_checked box30378_11_gram10_checked

def box30378_11 : CoherenceTree 12 := .box box30378_11_gram0

theorem box30378_11_checked : box30378_11.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30378_11_gram0)
    box30378_11_start_eq box30378_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
