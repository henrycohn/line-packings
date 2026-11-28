module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.box27031_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.box27031_15_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.box27031_15_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.box27031_15_gram287
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.box27031_15_gram356
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.box27031_15_gram435
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.box27031_15_gram498

/-! # Gram checks for row 27031 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_15_gram209 : Tree 12 := .split 1 0x7320 4 7 (-119787614801521) box27031_15_gram210 box27031_15_gram287
private theorem box27031_15_gram209_checked : box27031_15_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram209_run box27031_15_gram209_left_eq box27031_15_gram209_right_eq box27031_15_gram210_checked box27031_15_gram287_checked

def box27031_15_gram107 : Tree 12 := .split 0 0x0 0 7 (119787614801520) box27031_15_gram108 box27031_15_gram209
private theorem box27031_15_gram107_checked : box27031_15_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram107_run box27031_15_gram107_left_eq box27031_15_gram107_right_eq box27031_15_gram108_checked box27031_15_gram209_checked

def box27031_15_gram1 : Tree 12 := .split 0 0x0 0 10 (-116998173549382) box27031_15_gram2 box27031_15_gram107
private theorem box27031_15_gram1_checked : box27031_15_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram1_run box27031_15_gram1_left_eq box27031_15_gram1_right_eq box27031_15_gram2_checked box27031_15_gram107_checked

def box27031_15_gram355 : Tree 12 := .split 0 0x0 4 7 (-119787614801521) box27031_15_gram356 box27031_15_gram435
private theorem box27031_15_gram355_checked : box27031_15_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram354_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram355_run box27031_15_gram355_left_eq box27031_15_gram355_right_eq box27031_15_gram356_checked box27031_15_gram435_checked

def box27031_15_gram354 : Tree 12 := .split 0 0x0 0 10 (68403194650732) box27031_15_gram355 box27031_15_gram498
private theorem box27031_15_gram354_checked : box27031_15_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram354_run box27031_15_gram354_left_eq box27031_15_gram354_right_eq box27031_15_gram355_checked box27031_15_gram498_checked

def box27031_15_gram0 : Tree 12 := .split 8 0x4230213032102130321021303210a083 0 10 (-24297489449325) box27031_15_gram1 box27031_15_gram354
private theorem box27031_15_gram0_checked : box27031_15_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_start = true :=
  Tree.checkToFrom_split_eq box27031_15_gram0_run box27031_15_gram0_left_eq box27031_15_gram0_right_eq box27031_15_gram1_checked box27031_15_gram354_checked

def box27031_15 : CoherenceTree 12 := .box box27031_15_gram0

theorem box27031_15_checked : box27031_15.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27031_15_gram0)
    box27031_15_start_eq box27031_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
