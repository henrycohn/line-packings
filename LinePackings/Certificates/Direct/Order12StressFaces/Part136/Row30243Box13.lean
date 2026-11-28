module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13.box30243_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13.box30243_13_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13.box30243_13_gram32

/-! # Gram checks for row 30243 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30243_13_gram1 : Tree 12 := .split 0 0x0 3 4 (2090895571508) box30243_13_gram2 box30243_13_gram7
private theorem box30243_13_gram1_checked : box30243_13_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram1_run box30243_13_gram1_left_eq box30243_13_gram1_right_eq box30243_13_gram2_checked box30243_13_gram7_checked

def box30243_13_gram0 : Tree 12 := .split 6 0x318076536153805360534381 3 4 (71047258992863) box30243_13_gram1 box30243_13_gram32
private theorem box30243_13_gram0_checked : box30243_13_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_start = true :=
  Tree.checkToFrom_split_eq box30243_13_gram0_run box30243_13_gram0_left_eq box30243_13_gram0_right_eq box30243_13_gram1_checked box30243_13_gram32_checked

def box30243_13 : CoherenceTree 12 := .box box30243_13_gram0

theorem box30243_13_checked : box30243_13.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30243_13_gram0)
    box30243_13_start_eq box30243_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
