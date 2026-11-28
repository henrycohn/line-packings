module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.box30498_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.box30498_4_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.box30498_4_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.box30498_4_gram44

/-! # Gram checks for row 30498 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_4_gram5 : Tree 12 := .split 0 0x0 2 10 (-64837470614227) box30498_4_gram6 box30498_4_gram39
private theorem box30498_4_gram5_checked : box30498_4_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram5_run box30498_4_gram5_left_eq box30498_4_gram5_right_eq box30498_4_gram6_checked box30498_4_gram39_checked

def box30498_4_gram4 : Tree 12 := .split 0 0x0 5 10 (101004760933428) box30498_4_gram5 box30498_4_gram44
private theorem box30498_4_gram4_checked : box30498_4_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram4_run box30498_4_gram4_left_eq box30498_4_gram4_right_eq box30498_4_gram5_checked box30498_4_gram44_checked

def box30498_4_gram0 : Tree 12 := .split 1 0x9574 2 10 (-111770001300544) box30498_4_gram1 box30498_4_gram4
private theorem box30498_4_gram0_checked : box30498_4_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_start = true :=
  Tree.checkToFrom_split_eq box30498_4_gram0_run box30498_4_gram0_left_eq box30498_4_gram0_right_eq box30498_4_gram1_checked box30498_4_gram4_checked

def box30498_4 : CoherenceTree 12 := .box box30498_4_gram0

theorem box30498_4_checked : box30498_4.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30498_4_gram0)
    box30498_4_start_eq box30498_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
