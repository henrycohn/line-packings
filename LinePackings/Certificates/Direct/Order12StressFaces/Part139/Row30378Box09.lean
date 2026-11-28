module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09.box30378_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09.box30378_9_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09.box30378_9_gram28

/-! # Gram checks for row 30378 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_9_gram10 : Tree 12 := .split 1 0x98b7 7 8 (166111065757854) box30378_9_gram11 box30378_9_gram28
private theorem box30378_9_gram10_checked : box30378_9_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_9_gram10_run box30378_9_gram10_left_eq box30378_9_gram10_right_eq box30378_9_gram11_checked box30378_9_gram28_checked

def box30378_9_gram0 : Tree 12 := .split 14 0xb7a9a9b796b796bab7a9a9b7b7a9a9b7a69775b9b7a9b286a9746082 7 8 (125794823633716) box30378_9_gram1 box30378_9_gram10
private theorem box30378_9_gram0_checked : box30378_9_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_start = true :=
  Tree.checkToFrom_split_eq box30378_9_gram0_run box30378_9_gram0_left_eq box30378_9_gram0_right_eq box30378_9_gram1_checked box30378_9_gram10_checked

def box30378_9 : CoherenceTree 12 := .box box30378_9_gram0

theorem box30378_9_checked : box30378_9.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30378_9_gram0)
    box30378_9_start_eq box30378_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
