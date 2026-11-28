module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.box30498_9_gram90

/-! # Gram checks for row 30498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_9_gram34 : Tree 12 := .split 4 0x876242a770a676a2 5 10 (80158180435888) box30498_9_gram35 box30498_9_gram44
private theorem box30498_9_gram34_checked : box30498_9_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram34_run box30498_9_gram34_left_eq box30498_9_gram34_right_eq box30498_9_gram35_checked box30498_9_gram44_checked

def box30498_9_gram22 : Tree 12 := .split 0 0x0 2 10 (-91983619744444) box30498_9_gram23 box30498_9_gram34
private theorem box30498_9_gram22_checked : box30498_9_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram22_run box30498_9_gram22_left_eq box30498_9_gram22_right_eq box30498_9_gram23_checked box30498_9_gram34_checked

def box30498_9_gram4 : Tree 12 := .split 3 0x70a676a2a082 5 10 (61211255911230) box30498_9_gram5 box30498_9_gram22
private theorem box30498_9_gram4_checked : box30498_9_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram4_run box30498_9_gram4_left_eq box30498_9_gram4_right_eq box30498_9_gram5_checked box30498_9_gram22_checked

def box30498_9_gram3 : Tree 12 := .split 0 0x0 2 10 (-69094882116934) box30498_9_gram4 box30498_9_gram59
private theorem box30498_9_gram3_checked : box30498_9_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram3_run box30498_9_gram3_left_eq box30498_9_gram3_right_eq box30498_9_gram4_checked box30498_9_gram59_checked

def box30498_9_gram64 : Tree 12 := .split 3 0x876270a676a2 5 10 (115707491136762) box30498_9_gram65 box30498_9_gram84
private theorem box30498_9_gram64_checked : box30498_9_gram64.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram64_run box30498_9_gram64_left_eq box30498_9_gram64_right_eq box30498_9_gram65_checked box30498_9_gram84_checked

def box30498_9_gram62 : Tree 12 := .split 0 0x0 2 10 (-91983619744444) box30498_9_gram63 box30498_9_gram64
private theorem box30498_9_gram62_checked : box30498_9_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram62_run box30498_9_gram62_left_eq box30498_9_gram62_right_eq box30498_9_gram63_checked box30498_9_gram64_checked

def box30498_9_gram61 : Tree 12 := .split 2 0x32a7a082 5 10 (132309877312977) box30498_9_gram62 box30498_9_gram89
private theorem box30498_9_gram61_checked : box30498_9_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram61_run box30498_9_gram61_left_eq box30498_9_gram61_right_eq box30498_9_gram62_checked box30498_9_gram89_checked

def box30498_9_gram60 : Tree 12 := .split 1 0xa375 2 10 (-69094882116934) box30498_9_gram61 box30498_9_gram90
private theorem box30498_9_gram60_checked : box30498_9_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram60_run box30498_9_gram60_left_eq box30498_9_gram60_right_eq box30498_9_gram61_checked box30498_9_gram90_checked

def box30498_9_gram2 : Tree 12 := .split 1 0xa062 5 10 (99105104960547) box30498_9_gram3 box30498_9_gram60
private theorem box30498_9_gram2_checked : box30498_9_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram2_run box30498_9_gram2_left_eq box30498_9_gram2_right_eq box30498_9_gram3_checked box30498_9_gram60_checked

def box30498_9_gram0 : Tree 12 := .split 5 0x5497a397a28695746082 2 10 (-114872357371954) box30498_9_gram1 box30498_9_gram2
private theorem box30498_9_gram0_checked : box30498_9_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_start = true :=
  Tree.checkToFrom_split_eq box30498_9_gram0_run box30498_9_gram0_left_eq box30498_9_gram0_right_eq box30498_9_gram1_checked box30498_9_gram2_checked

def box30498_9 : CoherenceTree 12 := .box box30498_9_gram0

theorem box30498_9_checked : box30498_9.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30498_9_gram0)
    box30498_9_start_eq box30498_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
