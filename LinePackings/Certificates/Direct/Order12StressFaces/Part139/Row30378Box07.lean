module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.box30378_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.box30378_7_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.box30378_7_gram28

/-! # Gram checks for row 30378 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_7_gram10 : Tree 12 := .split 1 0x98b7 7 8 (165101237173770) box30378_7_gram11 box30378_7_gram28
private theorem box30378_7_gram10_checked : box30378_7_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_7_gram10_run box30378_7_gram10_left_eq box30378_7_gram10_right_eq box30378_7_gram11_checked box30378_7_gram28_checked

def box30378_7_gram0 : Tree 12 := .split 11 0x96b76130b7a9a9b7b7a9a9b775b6b796b28660823180 7 8 (123459103953564) box30378_7_gram1 box30378_7_gram10
private theorem box30378_7_gram0_checked : box30378_7_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_start = true :=
  Tree.checkToFrom_split_eq box30378_7_gram0_run box30378_7_gram0_left_eq box30378_7_gram0_right_eq box30378_7_gram1_checked box30378_7_gram10_checked

def box30378_7 : CoherenceTree 12 := .box box30378_7_gram0

theorem box30378_7_checked : box30378_7.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30378_7_gram0)
    box30378_7_start_eq box30378_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
