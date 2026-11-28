module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box09.box23072_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box09.box23072_9_gram36

/-! # Gram checks for row 23072 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23072_9_gram0 : Tree 12 := .split 13 0x718571202153706221303210b275a064215376a2a06264902130 1 11 (114872357371953) box23072_9_gram1 box23072_9_gram36
private theorem box23072_9_gram0_checked : box23072_9_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_start = true :=
  Tree.checkToFrom_split_eq box23072_9_gram0_run box23072_9_gram0_left_eq box23072_9_gram0_right_eq box23072_9_gram1_checked box23072_9_gram36_checked

def box23072_9 : CoherenceTree 12 := .box box23072_9_gram0

theorem box23072_9_checked : box23072_9.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23072_9_gram0)
    box23072_9_start_eq box23072_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
