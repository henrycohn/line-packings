module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box13.box30378_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box13.box30378_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box13.box30378_13_gram24

/-! # Gram checks for row 30378 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_13_gram10 : Tree 12 := .split 4 0x98a787baba9798b7 7 8 (158705299710634) box30378_13_gram11 box30378_13_gram24
private theorem box30378_13_gram10_checked : box30378_13_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_13_gram10_run box30378_13_gram10_left_eq box30378_13_gram10_right_eq box30378_13_gram11_checked box30378_13_gram24_checked

def box30378_13_gram0 : Tree 12 := .split 10 0x75b9b7a9a9b796b797bab7a987a9a9b7b796b286 7 8 (124693542579749) box30378_13_gram1 box30378_13_gram10
private theorem box30378_13_gram0_checked : box30378_13_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_start = true :=
  Tree.checkToFrom_split_eq box30378_13_gram0_run box30378_13_gram0_left_eq box30378_13_gram0_right_eq box30378_13_gram1_checked box30378_13_gram10_checked

def box30378_13 : CoherenceTree 12 := .box box30378_13_gram0

theorem box30378_13_checked : box30378_13.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30378_13_gram0)
    box30378_13_start_eq box30378_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
