module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10.box30378_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10.box30378_10_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10.box30378_10_gram26

/-! # Gram checks for row 30378 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_10_gram10 : Tree 12 := .split 1 0x98b7 7 8 (166078963989974) box30378_10_gram11 box30378_10_gram26
private theorem box30378_10_gram10_checked : box30378_10_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_10_gram10_run box30378_10_gram10_left_eq box30378_10_gram10_right_eq box30378_10_gram11_checked box30378_10_gram26_checked

def box30378_10_gram0 : Tree 12 := .split 7 0x96b775b9b7a9a9b7b796b2866082 7 8 (126633280960173) box30378_10_gram1 box30378_10_gram10
private theorem box30378_10_gram0_checked : box30378_10_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_start = true :=
  Tree.checkToFrom_split_eq box30378_10_gram0_run box30378_10_gram0_left_eq box30378_10_gram0_right_eq box30378_10_gram1_checked box30378_10_gram10_checked

def box30378_10 : CoherenceTree 12 := .box box30378_10_gram0

theorem box30378_10_checked : box30378_10.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30378_10_gram0)
    box30378_10_start_eq box30378_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
