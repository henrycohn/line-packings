module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09.box27696_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09.box27696_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09.box27696_9_gram30

/-! # Gram checks for row 27696 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27696_9_gram2 : Tree 12 := .split 0 0x0 6 7 (98148889505491) box27696_9_gram3 box27696_9_gram30
private theorem box27696_9_gram2_checked : box27696_9_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram2_run box27696_9_gram2_left_eq box27696_9_gram2_right_eq box27696_9_gram3_checked box27696_9_gram30_checked

def box27696_9_gram0 : Tree 12 := .split 4 0x7395618385638531 7 11 (-111547541549816) box27696_9_gram1 box27696_9_gram2
private theorem box27696_9_gram0_checked : box27696_9_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_start = true :=
  Tree.checkToFrom_split_eq box27696_9_gram0_run box27696_9_gram0_left_eq box27696_9_gram0_right_eq box27696_9_gram1_checked box27696_9_gram2_checked

def box27696_9 : CoherenceTree 12 := .box box27696_9_gram0

theorem box27696_9_checked : box27696_9.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27696_9_gram0)
    box27696_9_start_eq box27696_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
