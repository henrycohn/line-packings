module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.box27031_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.box27031_9_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.box27031_9_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.box27031_9_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.box27031_9_gram293
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.box27031_9_gram358
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.box27031_9_gram431
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.box27031_9_gram478

/-! # Gram checks for row 27031 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_9_gram2 : Tree 12 := .split 0 0x0 0 7 (115399824534877) box27031_9_gram3 box27031_9_gram64
private theorem box27031_9_gram2_checked : box27031_9_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram2_run box27031_9_gram2_left_eq box27031_9_gram2_right_eq box27031_9_gram3_checked box27031_9_gram64_checked

def box27031_9_gram213 : Tree 12 := .split 1 0x7320 4 7 (-115399824534878) box27031_9_gram214 box27031_9_gram293
private theorem box27031_9_gram213_checked : box27031_9_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram121_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram213_run box27031_9_gram213_left_eq box27031_9_gram213_right_eq box27031_9_gram214_checked box27031_9_gram293_checked

def box27031_9_gram121 : Tree 12 := .split 0 0x0 0 7 (115399824534877) box27031_9_gram122 box27031_9_gram213
private theorem box27031_9_gram121_checked : box27031_9_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram121_run box27031_9_gram121_left_eq box27031_9_gram121_right_eq box27031_9_gram122_checked box27031_9_gram213_checked

def box27031_9_gram1 : Tree 12 := .split 0 0x0 0 10 (-113492914236799) box27031_9_gram2 box27031_9_gram121
private theorem box27031_9_gram1_checked : box27031_9_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram1_run box27031_9_gram1_left_eq box27031_9_gram1_right_eq box27031_9_gram2_checked box27031_9_gram121_checked

def box27031_9_gram357 : Tree 12 := .split 0 0x0 4 7 (-115399824534878) box27031_9_gram358 box27031_9_gram431
private theorem box27031_9_gram357_checked : box27031_9_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram356_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram357_run box27031_9_gram357_left_eq box27031_9_gram357_right_eq box27031_9_gram358_checked box27031_9_gram431_checked

def box27031_9_gram356 : Tree 12 := .split 0 0x0 0 10 (74485741705287) box27031_9_gram357 box27031_9_gram478
private theorem box27031_9_gram356_checked : box27031_9_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram356_run box27031_9_gram356_left_eq box27031_9_gram356_right_eq box27031_9_gram357_checked box27031_9_gram478_checked

def box27031_9_gram0 : Tree 12 := .split 10 0x213042103210213032102130321021303210a083 0 10 (-19503586265756) box27031_9_gram1 box27031_9_gram356
private theorem box27031_9_gram0_checked : box27031_9_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_start = true :=
  Tree.checkToFrom_split_eq box27031_9_gram0_run box27031_9_gram0_left_eq box27031_9_gram0_right_eq box27031_9_gram1_checked box27031_9_gram356_checked

def box27031_9 : CoherenceTree 12 := .box box27031_9_gram0

theorem box27031_9_checked : box27031_9.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27031_9_gram0)
    box27031_9_start_eq box27031_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
