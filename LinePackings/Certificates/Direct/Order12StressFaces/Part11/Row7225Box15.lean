module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.box7225_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.box7225_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.box7225_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.box7225_15_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.box7225_15_gram44

/-! # Gram checks for row 7225 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box7225_15_gram28 : Tree 12 := .split 5 0x90737063605265215120 3 5 (-74831993377562) box7225_15_gram29 box7225_15_gram44
private theorem box7225_15_gram28_checked : box7225_15_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram28_run box7225_15_gram28_left_eq box7225_15_gram28_right_eq box7225_15_gram29_checked box7225_15_gram44_checked

def box7225_15_gram4 : Tree 12 := .split 0 0x0 0 5 (105417452621406) box7225_15_gram5 box7225_15_gram28
private theorem box7225_15_gram4_checked : box7225_15_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram4_run box7225_15_gram4_left_eq box7225_15_gram4_right_eq box7225_15_gram5_checked box7225_15_gram28_checked

def box7225_15_gram2 : Tree 12 := .split 22 0x21303261a3213210213032107261326121303210326121303210326121303210326121303210326121303210 3 10 (-110508200255301) box7225_15_gram3 box7225_15_gram4
private theorem box7225_15_gram2_checked : box7225_15_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram2_run box7225_15_gram2_left_eq box7225_15_gram2_right_eq box7225_15_gram3_checked box7225_15_gram4_checked

def box7225_15_gram0 : Tree 12 := .split 10 0x32614031213072b6b5869586b286516365824371 3 5 (-119787614801521) box7225_15_gram1 box7225_15_gram2
private theorem box7225_15_gram0_checked : box7225_15_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_start = true :=
  Tree.checkToFrom_split_eq box7225_15_gram0_run box7225_15_gram0_left_eq box7225_15_gram0_right_eq box7225_15_gram1_checked box7225_15_gram2_checked

def box7225_15 : CoherenceTree 12 := .box box7225_15_gram0

theorem box7225_15_checked : box7225_15.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box7225_15_gram0)
    box7225_15_start_eq box7225_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
