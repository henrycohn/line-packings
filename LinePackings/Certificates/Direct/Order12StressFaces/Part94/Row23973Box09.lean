module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box09.box23973_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box09.box23973_9_gram4

/-! # Gram checks for row 23973 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23973_9_gram0 : Tree 12 := .split 26 0x3240425340514321502121303240425340514321502132402130432132402130321042534321213032104251b041214021303210 0 7 (157317546951479) box23973_9_gram1 box23973_9_gram4
private theorem box23973_9_gram0_checked : box23973_9_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_9_start = true :=
  Tree.checkToFrom_split_eq box23973_9_gram0_run box23973_9_gram0_left_eq box23973_9_gram0_right_eq box23973_9_gram1_checked box23973_9_gram4_checked

def box23973_9 : CoherenceTree 12 := .box box23973_9_gram0

theorem box23973_9_checked : box23973_9.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23973_9_gram0)
    box23973_9_start_eq box23973_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
