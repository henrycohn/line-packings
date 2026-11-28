module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.box30498_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.box30498_6_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.box30498_6_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.box30498_6_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.box30498_6_gram52

/-! # Gram checks for row 30498 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_6_gram4 : Tree 12 := .split 1 0xa082 5 10 (60198106232490) box30498_6_gram5 box30498_6_gram20
private theorem box30498_6_gram4_checked : box30498_6_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram4_run box30498_6_gram4_left_eq box30498_6_gram4_right_eq box30498_6_gram5_checked box30498_6_gram20_checked

def box30498_6_gram3 : Tree 12 := .split 0 0x0 2 10 (-66641564686245) box30498_6_gram4 box30498_6_gram47
private theorem box30498_6_gram3_checked : box30498_6_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram3_run box30498_6_gram3_left_eq box30498_6_gram3_right_eq box30498_6_gram4_checked box30498_6_gram47_checked

def box30498_6_gram2 : Tree 12 := .split 0 0x0 5 10 (100332104379002) box30498_6_gram3 box30498_6_gram52
private theorem box30498_6_gram2_checked : box30498_6_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram2_run box30498_6_gram2_left_eq box30498_6_gram2_right_eq box30498_6_gram3_checked box30498_6_gram52_checked

def box30498_6_gram0 : Tree 12 := .split 3 0x549795746082 2 10 (-113219021286511) box30498_6_gram1 box30498_6_gram2
private theorem box30498_6_gram0_checked : box30498_6_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_start = true :=
  Tree.checkToFrom_split_eq box30498_6_gram0_run box30498_6_gram0_left_eq box30498_6_gram0_right_eq box30498_6_gram1_checked box30498_6_gram2_checked

def box30498_6 : CoherenceTree 12 := .box box30498_6_gram0

theorem box30498_6_checked : box30498_6.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30498_6_gram0)
    box30498_6_start_eq box30498_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
