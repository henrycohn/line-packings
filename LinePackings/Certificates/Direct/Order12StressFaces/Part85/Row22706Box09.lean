module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.box22706_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.box22706_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.box22706_9_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.box22706_9_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.box22706_9_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.box22706_9_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.box22706_9_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.box22706_9_gram56

/-! # Gram checks for row 22706 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_9_gram5 : Tree 12 := .split 0 0x0 4 5 (94644550425807) box22706_9_gram6 box22706_9_gram21
private theorem box22706_9_gram5_checked : box22706_9_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram5_run box22706_9_gram5_left_eq box22706_9_gram5_right_eq box22706_9_gram6_checked box22706_9_gram21_checked

def box22706_9_gram3 : Tree 12 := .split 1 0xa154 0 5 (166794288464647) box22706_9_gram4 box22706_9_gram5
private theorem box22706_9_gram3_checked : box22706_9_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram3_run box22706_9_gram3_left_eq box22706_9_gram3_right_eq box22706_9_gram4_checked box22706_9_gram5_checked

def box22706_9_gram1 : Tree 12 := .split 11 0x21303210215332107532213032102153213032102153 4 5 (72287998934570) box22706_9_gram2 box22706_9_gram3
private theorem box22706_9_gram1_checked : box22706_9_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram1_run box22706_9_gram1_left_eq box22706_9_gram1_right_eq box22706_9_gram2_checked box22706_9_gram3_checked

def box22706_9_gram35 : Tree 12 := .split 5 0xa34164904390a0514051 4 5 (139357653408281) box22706_9_gram36 box22706_9_gram47
private theorem box22706_9_gram35_checked : box22706_9_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram35_run box22706_9_gram35_left_eq box22706_9_gram35_right_eq box22706_9_gram36_checked box22706_9_gram47_checked

def box22706_9_gram33 : Tree 12 := .split 1 0xa154 0 5 (166794288464647) box22706_9_gram34 box22706_9_gram35
private theorem box22706_9_gram33_checked : box22706_9_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box22706_9_gram33_run box22706_9_gram33_left_eq box22706_9_gram33_right_eq box22706_9_gram34_checked box22706_9_gram35_checked

def box22706_9_gram32 : Tree 12 := .split 12 0x213032102153321021303210215332102153213032102153 4 5 (161714204899518) box22706_9_gram33 box22706_9_gram56
private theorem box22706_9_gram32_checked : box22706_9_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_9_gram32_run box22706_9_gram32_left_eq box22706_9_gram32_right_eq box22706_9_gram33_checked box22706_9_gram56_checked

def box22706_9_gram0 : Tree 12 := .split 13 0x5031502121303210215385715371735132518531649021303210 4 5 (117001101917044) box22706_9_gram1 box22706_9_gram32
private theorem box22706_9_gram0_checked : box22706_9_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_start = true :=
  Tree.checkToFrom_split_eq box22706_9_gram0_run box22706_9_gram0_left_eq box22706_9_gram0_right_eq box22706_9_gram1_checked box22706_9_gram32_checked

def box22706_9 : CoherenceTree 12 := .box box22706_9_gram0

theorem box22706_9_checked : box22706_9.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22706_9_gram0)
    box22706_9_start_eq box22706_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
