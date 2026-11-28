module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box10.box17549_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box10.box17549_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box10.box17549_10_gram26

/-! # Gram checks for row 17549 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17549_10_gram4 : Tree 12 := .split 0 0x0 1 2 (89150402626726) box17549_10_gram5 box17549_10_gram26
private theorem box17549_10_gram4_checked : box17549_10_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_10_gram4_run box17549_10_gram4_left_eq box17549_10_gram4_right_eq box17549_10_gram5_checked box17549_10_gram26_checked

def box17549_10_gram0 : Tree 12 := .split 0 0x0 1 5 (118224929257558) box17549_10_gram1 box17549_10_gram4
private theorem box17549_10_gram0_checked : box17549_10_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_start = true :=
  Tree.checkToFrom_split_eq box17549_10_gram0_run box17549_10_gram0_left_eq box17549_10_gram0_right_eq box17549_10_gram1_checked box17549_10_gram4_checked

def box17549_10 : CoherenceTree 12 := .box box17549_10_gram0

theorem box17549_10_checked : box17549_10.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17549_10_gram0)
    box17549_10_start_eq box17549_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
