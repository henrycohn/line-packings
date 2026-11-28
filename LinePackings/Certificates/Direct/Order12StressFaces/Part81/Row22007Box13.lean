module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.box22007_13_gram78

/-! # Gram checks for row 22007 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_13_gram3 : Tree 12 := .split 2 0x60727420 1 2 (86627611000738) box22007_13_gram4 box22007_13_gram17
private theorem box22007_13_gram3_checked : box22007_13_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box22007_13_gram3_run box22007_13_gram3_left_eq box22007_13_gram3_right_eq box22007_13_gram4_checked box22007_13_gram17_checked

def box22007_13_gram43 : Tree 12 := .split 7 0x7532745154217321532150213210 0 7 (199011355437148) box22007_13_gram44 box22007_13_gram49
private theorem box22007_13_gram43_checked : box22007_13_gram43.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram43_run box22007_13_gram43_left_eq box22007_13_gram43_right_eq box22007_13_gram44_checked box22007_13_gram49_checked

def box22007_13_gram41 : Tree 12 := .split 3 0x863282717120 1 2 (71632725084858) box22007_13_gram42 box22007_13_gram43
private theorem box22007_13_gram41_checked : box22007_13_gram41.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram41_run box22007_13_gram41_left_eq box22007_13_gram41_right_eq box22007_13_gram42_checked box22007_13_gram43_checked

def box22007_13_gram27 : Tree 12 := .split 4 0x6542543243213210 0 7 (189062725038723) box22007_13_gram28 box22007_13_gram41
private theorem box22007_13_gram27_checked : box22007_13_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box22007_13_gram27_run box22007_13_gram27_left_eq box22007_13_gram27_right_eq box22007_13_gram28_checked box22007_13_gram41_checked

def box22007_13_gram70 : Tree 12 := .split 5 0x60728632827173207120 1 2 (96637891150620) box22007_13_gram71 box22007_13_gram78
private theorem box22007_13_gram70_checked : box22007_13_gram70.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram70_run box22007_13_gram70_left_eq box22007_13_gram70_right_eq box22007_13_gram71_checked box22007_13_gram78_checked

def box22007_13_gram56 : Tree 12 := .split 5 0x65425432432121303210 0 7 (189062725038723) box22007_13_gram57 box22007_13_gram70
private theorem box22007_13_gram56_checked : box22007_13_gram56.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram56_run box22007_13_gram56_left_eq box22007_13_gram56_right_eq box22007_13_gram57_checked box22007_13_gram70_checked

def box22007_13_gram26 : Tree 12 := .split 0 0x0 1 2 (86627611000738) box22007_13_gram27 box22007_13_gram56
private theorem box22007_13_gram26_checked : box22007_13_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram26_run box22007_13_gram26_left_eq box22007_13_gram26_right_eq box22007_13_gram27_checked box22007_13_gram56_checked

def box22007_13_gram2 : Tree 12 := .split 0 0x0 0 7 (169165464241873) box22007_13_gram3 box22007_13_gram26
private theorem box22007_13_gram2_checked : box22007_13_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram2_run box22007_13_gram2_left_eq box22007_13_gram2_right_eq box22007_13_gram3_checked box22007_13_gram26_checked

def box22007_13_gram0 : Tree 12 := .split 15 0x213032102153321021532130321021532130321021538531946021303210 0 7 (129370942648173) box22007_13_gram1 box22007_13_gram2
private theorem box22007_13_gram0_checked : box22007_13_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_start = true :=
  Tree.checkToFrom_split_eq box22007_13_gram0_run box22007_13_gram0_left_eq box22007_13_gram0_right_eq box22007_13_gram1_checked box22007_13_gram2_checked

def box22007_13 : CoherenceTree 12 := .box box22007_13_gram0

theorem box22007_13_checked : box22007_13.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22007_13_gram0)
    box22007_13_start_eq box22007_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
