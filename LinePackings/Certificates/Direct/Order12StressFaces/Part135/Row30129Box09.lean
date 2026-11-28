module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.box30129_9_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.box30129_9_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.box30129_9_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.box30129_9_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.box30129_9_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.box30129_9_gram142

/-! # Gram checks for row 30129 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_9_gram4 : Tree 12 := .split 4 0x85baba8585baba85 4 5 (72287998934570) box30129_9_gram5 box30129_9_gram18
private theorem box30129_9_gram4_checked : box30129_9_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram4_run box30129_9_gram4_left_eq box30129_9_gram4_right_eq box30129_9_gram5_checked box30129_9_gram18_checked

def box30129_9_gram3 : Tree 12 := .split 0 0x0 5 8 (-84206047216767) box30129_9_gram4 box30129_9_gram39
private theorem box30129_9_gram3_checked : box30129_9_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram3_run box30129_9_gram3_left_eq box30129_9_gram3_right_eq box30129_9_gram4_checked box30129_9_gram39_checked

def box30129_9_gram2 : Tree 12 := .split 1 0x4295 2 8 (-135268864366168) box30129_9_gram3 box30129_9_gram58
private theorem box30129_9_gram2_checked : box30129_9_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram2_run box30129_9_gram2_left_eq box30129_9_gram2_right_eq box30129_9_gram3_checked box30129_9_gram58_checked

def box30129_9_gram1 : Tree 12 := .split 0 0x0 4 5 (117001101917044) box30129_9_gram2 box30129_9_gram81
private theorem box30129_9_gram1_checked : box30129_9_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram1_run box30129_9_gram1_left_eq box30129_9_gram1_right_eq box30129_9_gram2_checked box30129_9_gram81_checked

def box30129_9_gram0 : Tree 12 := .split 3 0x85ba65b282b5 2 8 (-63055486524495) box30129_9_gram1 box30129_9_gram142
private theorem box30129_9_gram0_checked : box30129_9_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_start = true :=
  Tree.checkToFrom_split_eq box30129_9_gram0_run box30129_9_gram0_left_eq box30129_9_gram0_right_eq box30129_9_gram1_checked box30129_9_gram142_checked

def box30129_9 : CoherenceTree 12 := .box box30129_9_gram0

theorem box30129_9_checked : box30129_9.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30129_9_gram0)
    box30129_9_start_eq box30129_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
