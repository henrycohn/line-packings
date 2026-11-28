module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box13.box30396_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box13.box30396_13_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box13.box30396_13_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box13.box30396_13_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box13.box30396_13_gram36

/-! # Gram checks for row 30396 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30396_13_gram2 : Tree 12 := .split 2 0x61808063 0 6 (40134752277704) box30396_13_gram3 box30396_13_gram10
private theorem box30396_13_gram2_checked : box30396_13_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30396_13_gram2_run box30396_13_gram2_left_eq box30396_13_gram2_right_eq box30396_13_gram3_checked box30396_13_gram10_checked

def box30396_13_gram19 : Tree 12 := .split 3 0x829370633260 0 6 (60651512925908) box30396_13_gram20 box30396_13_gram29
private theorem box30396_13_gram19_checked : box30396_13_gram19.checkToFrom row30396Orientation.signs (fun _ => false) box30396_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30396_13_gram19_run box30396_13_gram19_left_eq box30396_13_gram19_right_eq box30396_13_gram20_checked box30396_13_gram29_checked

def box30396_13_gram1 : Tree 12 := .split 2 0x90866120 0 6 (50393132601806) box30396_13_gram2 box30396_13_gram19
private theorem box30396_13_gram1_checked : box30396_13_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_13_gram1_run box30396_13_gram1_left_eq box30396_13_gram1_right_eq box30396_13_gram2_checked box30396_13_gram19_checked

def box30396_13_gram0 : Tree 12 := .split 10 0x603232606032a08172b9b69782957263a0637063 0 6 (70909893250011) box30396_13_gram1 box30396_13_gram36
private theorem box30396_13_gram0_checked : box30396_13_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_13_start = true :=
  Tree.checkToFrom_split_eq box30396_13_gram0_run box30396_13_gram0_left_eq box30396_13_gram0_right_eq box30396_13_gram1_checked box30396_13_gram36_checked

def box30396_13 : CoherenceTree 12 := .box box30396_13_gram0

theorem box30396_13_checked : box30396_13.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30396_13_gram0)
    box30396_13_start_eq box30396_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
