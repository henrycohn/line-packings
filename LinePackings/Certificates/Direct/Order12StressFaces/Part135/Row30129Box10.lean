module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.box30129_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.box30129_10_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.box30129_10_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.box30129_10_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.box30129_10_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.box30129_10_gram138

/-! # Gram checks for row 30129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_10_gram4 : Tree 12 := .split 2 0x85baba85 4 5 (72829797055200) box30129_10_gram5 box30129_10_gram18
private theorem box30129_10_gram4_checked : box30129_10_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram4_run box30129_10_gram4_left_eq box30129_10_gram4_right_eq box30129_10_gram5_checked box30129_10_gram18_checked

def box30129_10_gram3 : Tree 12 := .split 0 0x0 5 8 (-84802342849890) box30129_10_gram4 box30129_10_gram41
private theorem box30129_10_gram3_checked : box30129_10_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram3_run box30129_10_gram3_left_eq box30129_10_gram3_right_eq box30129_10_gram4_checked box30129_10_gram41_checked

def box30129_10_gram2 : Tree 12 := .split 0 0x0 2 8 (-136429311912781) box30129_10_gram3 box30129_10_gram60
private theorem box30129_10_gram2_checked : box30129_10_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram2_run box30129_10_gram2_left_eq box30129_10_gram2_right_eq box30129_10_gram3_checked box30129_10_gram60_checked

def box30129_10_gram1 : Tree 12 := .split 0 0x0 4 5 (117061413710058) box30129_10_gram2 box30129_10_gram85
private theorem box30129_10_gram1_checked : box30129_10_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram1_run box30129_10_gram1_left_eq box30129_10_gram1_right_eq box30129_10_gram2_checked box30129_10_gram85_checked

def box30129_10_gram0 : Tree 12 := .split 4 0x65b285ba82b554a1 2 8 (-65006945710788) box30129_10_gram1 box30129_10_gram138
private theorem box30129_10_gram0_checked : box30129_10_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_start = true :=
  Tree.checkToFrom_split_eq box30129_10_gram0_run box30129_10_gram0_left_eq box30129_10_gram0_right_eq box30129_10_gram1_checked box30129_10_gram138_checked

def box30129_10 : CoherenceTree 12 := .box box30129_10_gram0

theorem box30129_10_checked : box30129_10.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30129_10_gram0)
    box30129_10_start_eq box30129_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
