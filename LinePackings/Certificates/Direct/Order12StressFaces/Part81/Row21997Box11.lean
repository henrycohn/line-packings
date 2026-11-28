module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.box21997_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.box21997_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.box21997_11_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.box21997_11_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.box21997_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.box21997_11_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.box21997_11_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.box21997_11_gram36

/-! # Gram checks for row 21997 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21997_11_gram12 : Tree 12 := .split 50 0x60b24091b690946060b2b69060b2b69060b2b690b25360b23210a09782b3b253b7819781b6907190213032102130321060b2b69021303210b7839083b25360b2b6902130321021b57385718595b385b391b381b380b3b253a3b153b1a0b150b1b051b031 6 7 (131276023233285) box21997_11_gram13 box21997_11_gram24
private theorem box21997_11_gram12_checked : box21997_11_gram12.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box21997_11_gram12_run box21997_11_gram12_left_eq box21997_11_gram12_right_eq box21997_11_gram13_checked box21997_11_gram24_checked

def box21997_11_gram8 : Tree 12 := .split 15 0xa197a0917190a097908370918410a197718585b391b381b380b3b051b031 1 11 (122967069511796) box21997_11_gram9 box21997_11_gram12
private theorem box21997_11_gram8_checked : box21997_11_gram8.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box21997_11_gram8_run box21997_11_gram8_left_eq box21997_11_gram8_right_eq box21997_11_gram9_checked box21997_11_gram12_checked

def box21997_11_gram6 : Tree 12 := .split 7 0x71902130321021b570917185b051 1 11 (121301361182880) box21997_11_gram7 box21997_11_gram8
private theorem box21997_11_gram6_checked : box21997_11_gram6.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box21997_11_gram6_run box21997_11_gram6_left_eq box21997_11_gram6_right_eq box21997_11_gram7_checked box21997_11_gram8_checked

def box21997_11_gram5 : Tree 12 := .split 6 0xb490908380b3b05150213210 1 11 (124632777840713) box21997_11_gram6 box21997_11_gram35
private theorem box21997_11_gram5_checked : box21997_11_gram5.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box21997_11_gram5_run box21997_11_gram5_left_eq box21997_11_gram5_right_eq box21997_11_gram6_checked box21997_11_gram35_checked

def box21997_11_gram3 : Tree 12 := .split 5 0x21b5b2532130321021b5 1 11 (117969944525047) box21997_11_gram4 box21997_11_gram5
private theorem box21997_11_gram3_checked : box21997_11_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box21997_11_gram3_run box21997_11_gram3_left_eq box21997_11_gram3_right_eq box21997_11_gram4_checked box21997_11_gram5_checked

def box21997_11_gram2 : Tree 12 := .split 3 0x8091712091b5 1 11 (131295611156380) box21997_11_gram3 box21997_11_gram36
private theorem box21997_11_gram2_checked : box21997_11_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_11_gram2_run box21997_11_gram2_left_eq box21997_11_gram2_right_eq box21997_11_gram3_checked box21997_11_gram36_checked

def box21997_11_gram0 : Tree 12 := .split 19 0x2153b1323210b253215321303210215321303210b2959283215321303210218595b3b0939583 1 11 (104644277893714) box21997_11_gram1 box21997_11_gram2
private theorem box21997_11_gram0_checked : box21997_11_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_start = true :=
  Tree.checkToFrom_split_eq box21997_11_gram0_run box21997_11_gram0_left_eq box21997_11_gram0_right_eq box21997_11_gram1_checked box21997_11_gram2_checked

def box21997_11 : CoherenceTree 12 := .box box21997_11_gram0

theorem box21997_11_checked : box21997_11.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21997_11_gram0)
    box21997_11_start_eq box21997_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
