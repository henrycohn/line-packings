module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.box30498_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.box30498_8_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.box30498_8_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.box30498_8_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.box30498_8_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.box30498_8_gram60

/-! # Gram checks for row 30498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_8_gram22 : Tree 12 := .split 0 0x0 2 10 (-91561698861648) box30498_8_gram23 box30498_8_gram32
private theorem box30498_8_gram22_checked : box30498_8_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram22_run box30498_8_gram22_left_eq box30498_8_gram22_right_eq box30498_8_gram23_checked box30498_8_gram32_checked

def box30498_8_gram4 : Tree 12 := .split 1 0xa082 5 10 (60887503889422) box30498_8_gram5 box30498_8_gram22
private theorem box30498_8_gram4_checked : box30498_8_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram4_run box30498_8_gram4_left_eq box30498_8_gram4_right_eq box30498_8_gram5_checked box30498_8_gram22_checked

def box30498_8_gram3 : Tree 12 := .split 0 0x0 2 10 (-68451477373796) box30498_8_gram4 box30498_8_gram55
private theorem box30498_8_gram3_checked : box30498_8_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram3_run box30498_8_gram3_left_eq box30498_8_gram3_right_eq box30498_8_gram4_checked box30498_8_gram55_checked

def box30498_8_gram2 : Tree 12 := .split 0 0x0 5 10 (99543973380752) box30498_8_gram3 box30498_8_gram60
private theorem box30498_8_gram2_checked : box30498_8_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram2_run box30498_8_gram2_left_eq box30498_8_gram2_right_eq box30498_8_gram3_checked box30498_8_gram60_checked

def box30498_8_gram0 : Tree 12 := .split 3 0x549795746082 2 10 (-114671920349500) box30498_8_gram1 box30498_8_gram2
private theorem box30498_8_gram0_checked : box30498_8_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_start = true :=
  Tree.checkToFrom_split_eq box30498_8_gram0_run box30498_8_gram0_left_eq box30498_8_gram0_right_eq box30498_8_gram1_checked box30498_8_gram2_checked

def box30498_8 : CoherenceTree 12 := .box box30498_8_gram0

theorem box30498_8_checked : box30498_8.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30498_8_gram0)
    box30498_8_start_eq box30498_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
