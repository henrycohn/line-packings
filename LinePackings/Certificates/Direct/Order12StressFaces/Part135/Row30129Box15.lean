module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.box30129_15_gram188

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_15_gram42 : Tree 12 := .split 0 0x0 5 8 (-112421498256568) box30129_15_gram43 box30129_15_gram44
private theorem box30129_15_gram42_checked : box30129_15_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram42_run box30129_15_gram42_left_eq box30129_15_gram42_right_eq box30129_15_gram43_checked box30129_15_gram44_checked

def box30129_15_gram24 : Tree 12 := .split 2 0xb194b485 2 8 (-176082766348873) box30129_15_gram25 box30129_15_gram42
private theorem box30129_15_gram24_checked : box30129_15_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram24_run box30129_15_gram24_left_eq box30129_15_gram24_right_eq box30129_15_gram25_checked box30129_15_gram42_checked

def box30129_15_gram4 : Tree 12 := .split 5 0x85baba8585ba86b5ba85 4 5 (75518390487554) box30129_15_gram5 box30129_15_gram24
private theorem box30129_15_gram4_checked : box30129_15_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram4_run box30129_15_gram4_left_eq box30129_15_gram4_right_eq box30129_15_gram5_checked box30129_15_gram24_checked

def box30129_15_gram3 : Tree 12 := .split 0 0x0 5 8 (-87716135059858) box30129_15_gram4 box30129_15_gram67
private theorem box30129_15_gram3_checked : box30129_15_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram3_run box30129_15_gram3_left_eq box30129_15_gram3_right_eq box30129_15_gram4_checked box30129_15_gram67_checked

def box30129_15_gram92 : Tree 12 := .split 0 0x0 5 8 (-87716135059858) box30129_15_gram93 box30129_15_gram112
private theorem box30129_15_gram92_checked : box30129_15_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram92_run box30129_15_gram92_left_eq box30129_15_gram92_right_eq box30129_15_gram93_checked box30129_15_gram112_checked

def box30129_15_gram2 : Tree 12 := .split 2 0x91544251 2 8 (-142466675048307) box30129_15_gram3 box30129_15_gram92
private theorem box30129_15_gram2_checked : box30129_15_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram2_run box30129_15_gram2_left_eq box30129_15_gram2_right_eq box30129_15_gram3_checked box30129_15_gram92_checked

def box30129_15_gram133 : Tree 12 := .split 2 0xb4855041 2 8 (-142466675048307) box30129_15_gram134 box30129_15_gram159
private theorem box30129_15_gram133_checked : box30129_15_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram133_run box30129_15_gram133_left_eq box30129_15_gram133_right_eq box30129_15_gram134_checked box30129_15_gram159_checked

def box30129_15_gram1 : Tree 12 := .split 0 0x0 4 5 (117282897398217) box30129_15_gram2 box30129_15_gram133
private theorem box30129_15_gram1_checked : box30129_15_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram1_run box30129_15_gram1_left_eq box30129_15_gram1_right_eq box30129_15_gram2_checked box30129_15_gram133_checked

def box30129_15_gram0 : Tree 12 := .split 6 0x85baa6b5a2b582b565b254a1 2 8 (-75234492447175) box30129_15_gram1 box30129_15_gram188
private theorem box30129_15_gram0_checked : box30129_15_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_start = true :=
  Tree.checkToFrom_split_eq box30129_15_gram0_run box30129_15_gram0_left_eq box30129_15_gram0_right_eq box30129_15_gram1_checked box30129_15_gram188_checked

def box30129_15 : CoherenceTree 12 := .box box30129_15_gram0

theorem box30129_15_checked : box30129_15.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30129_15_gram0)
    box30129_15_start_eq box30129_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
