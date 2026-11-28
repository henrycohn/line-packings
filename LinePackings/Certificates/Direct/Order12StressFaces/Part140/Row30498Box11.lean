module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.box30498_11_gram134

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_11_gram68 : Tree 12 := .split 6 0xa120215065a775a250a2a072 5 10 (89054781483539) box30498_11_gram69 box30498_11_gram76
private theorem box30498_11_gram68_checked : box30498_11_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram68_run box30498_11_gram68_left_eq box30498_11_gram68_right_eq box30498_11_gram69_checked box30498_11_gram76_checked

def box30498_11_gram56 : Tree 12 := .split 3 0xb7628762b2a5 2 10 (-81468816110441) box30498_11_gram57 box30498_11_gram68
private theorem box30498_11_gram56_checked : box30498_11_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram56_run box30498_11_gram56_left_eq box30498_11_gram56_right_eq box30498_11_gram57_checked box30498_11_gram68_checked

def box30498_11_gram42 : Tree 12 := .split 3 0x70a676a2a072 5 10 (79974951329476) box30498_11_gram43 box30498_11_gram56
private theorem box30498_11_gram42_checked : box30498_11_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram42_run box30498_11_gram42_left_eq box30498_11_gram42_right_eq box30498_11_gram43_checked box30498_11_gram56_checked

def box30498_11_gram28 : Tree 12 := .split 0 0x0 2 10 (-92663385251509) box30498_11_gram29 box30498_11_gram42
private theorem box30498_11_gram28_checked : box30498_11_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram28_run box30498_11_gram28_left_eq box30498_11_gram28_right_eq box30498_11_gram29_checked box30498_11_gram42_checked

def box30498_11_gram4 : Tree 12 := .split 3 0x70a676a2a082 5 10 (61815291021350) box30498_11_gram5 box30498_11_gram28
private theorem box30498_11_gram4_checked : box30498_11_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram4_run box30498_11_gram4_left_eq box30498_11_gram4_right_eq box30498_11_gram5_checked box30498_11_gram28_checked

def box30498_11_gram3 : Tree 12 := .split 0 0x0 2 10 (-70274246969372) box30498_11_gram4 box30498_11_gram85
private theorem box30498_11_gram3_checked : box30498_11_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram3_run box30498_11_gram3_left_eq box30498_11_gram3_right_eq box30498_11_gram4_checked box30498_11_gram85_checked

def box30498_11_gram101 : Tree 12 := .split 2 0x876292a7 5 10 (106041273033833) box30498_11_gram102 box30498_11_gram117
private theorem box30498_11_gram101_checked : box30498_11_gram101.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram101_run box30498_11_gram101_left_eq box30498_11_gram101_right_eq box30498_11_gram102_checked box30498_11_gram117_checked

def box30498_11_gram91 : Tree 12 := .split 0 0x0 2 10 (-81468816110441) box30498_11_gram92 box30498_11_gram101
private theorem box30498_11_gram91_checked : box30498_11_gram91.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram90_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram91_run box30498_11_gram91_left_eq box30498_11_gram91_right_eq box30498_11_gram92_checked box30498_11_gram101_checked

def box30498_11_gram90 : Tree 12 := .split 2 0x76a2a072 5 10 (113947934430064) box30498_11_gram91 box30498_11_gram126
private theorem box30498_11_gram90_checked : box30498_11_gram90.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram90_run box30498_11_gram90_left_eq box30498_11_gram90_right_eq box30498_11_gram91_checked box30498_11_gram126_checked

def box30498_11_gram88 : Tree 12 := .split 1 0xb7a5 2 10 (-92663385251509) box30498_11_gram89 box30498_11_gram90
private theorem box30498_11_gram88_checked : box30498_11_gram88.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram88_run box30498_11_gram88_left_eq box30498_11_gram88_right_eq box30498_11_gram89_checked box30498_11_gram90_checked

def box30498_11_gram87 : Tree 12 := .split 2 0x703232a7 5 10 (129761257222526) box30498_11_gram88 box30498_11_gram133
private theorem box30498_11_gram87_checked : box30498_11_gram87.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram86_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram87_run box30498_11_gram87_left_eq box30498_11_gram87_right_eq box30498_11_gram88_checked box30498_11_gram133_checked

def box30498_11_gram86 : Tree 12 := .split 1 0xa375 2 10 (-70274246969372) box30498_11_gram87 box30498_11_gram134
private theorem box30498_11_gram86_checked : box30498_11_gram86.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram86_run box30498_11_gram86_left_eq box30498_11_gram86_right_eq box30498_11_gram87_checked box30498_11_gram134_checked

def box30498_11_gram2 : Tree 12 := .split 1 0xa062 5 10 (98134611637602) box30498_11_gram3 box30498_11_gram86
private theorem box30498_11_gram2_checked : box30498_11_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram2_run box30498_11_gram2_left_eq box30498_11_gram2_right_eq box30498_11_gram3_checked box30498_11_gram86_checked

def box30498_11_gram0 : Tree 12 := .split 3 0x5497a3979574 2 10 (-115052523533645) box30498_11_gram1 box30498_11_gram2
private theorem box30498_11_gram0_checked : box30498_11_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_start = true :=
  Tree.checkToFrom_split_eq box30498_11_gram0_run box30498_11_gram0_left_eq box30498_11_gram0_right_eq box30498_11_gram1_checked box30498_11_gram2_checked

def box30498_11 : CoherenceTree 12 := .box box30498_11_gram0

theorem box30498_11_checked : box30498_11.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30498_11_gram0)
    box30498_11_start_eq box30498_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
