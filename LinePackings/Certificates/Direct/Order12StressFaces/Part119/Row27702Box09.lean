module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.box27702_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.box27702_9_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.box27702_9_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.box27702_9_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.box27702_9_gram92

/-! # Gram checks for row 27702 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_9_gram51 : Tree 12 := .split 1 0xb041 3 11 (-87523916866473) box27702_9_gram52 box27702_9_gram81
private theorem box27702_9_gram51_checked : box27702_9_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram51_run box27702_9_gram51_left_eq box27702_9_gram51_right_eq box27702_9_gram52_checked box27702_9_gram81_checked

def box27702_9_gram37 : Tree 12 := .split 1 0x43b9 1 11 (64807914850578) box27702_9_gram38 box27702_9_gram51
private theorem box27702_9_gram37_checked : box27702_9_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram37_run box27702_9_gram37_left_eq box27702_9_gram37_right_eq box27702_9_gram38_checked box27702_9_gram51_checked

def box27702_9_gram1 : Tree 12 := .split 0 0x0 3 11 (-127510025313596) box27702_9_gram2 box27702_9_gram37
private theorem box27702_9_gram1_checked : box27702_9_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram1_run box27702_9_gram1_left_eq box27702_9_gram1_right_eq box27702_9_gram2_checked box27702_9_gram37_checked

def box27702_9_gram0 : Tree 12 := .split 15 0xb29692b6b29692b6b2962130321092b6b29692b6b296213092b6b386b041 1 11 (106298422839242) box27702_9_gram1 box27702_9_gram92
private theorem box27702_9_gram0_checked : box27702_9_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_start = true :=
  Tree.checkToFrom_split_eq box27702_9_gram0_run box27702_9_gram0_left_eq box27702_9_gram0_right_eq box27702_9_gram1_checked box27702_9_gram92_checked

def box27702_9 : CoherenceTree 12 := .box box27702_9_gram0

theorem box27702_9_checked : box27702_9.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27702_9_gram0)
    box27702_9_start_eq box27702_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
