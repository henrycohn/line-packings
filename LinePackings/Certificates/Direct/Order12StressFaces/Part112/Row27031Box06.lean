module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.box27031_6_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.box27031_6_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.box27031_6_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.box27031_6_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.box27031_6_gram297
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.box27031_6_gram358
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.box27031_6_gram425
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.box27031_6_gram466

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_6_gram2 : Tree 12 := .split 0 0x0 0 7 (113219021286510) box27031_6_gram3 box27031_6_gram72
private theorem box27031_6_gram2_checked : box27031_6_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram2_run box27031_6_gram2_left_eq box27031_6_gram2_right_eq box27031_6_gram3_checked box27031_6_gram72_checked

def box27031_6_gram223 : Tree 12 := .split 1 0x7320 4 7 (-113219021286511) box27031_6_gram224 box27031_6_gram297
private theorem box27031_6_gram223_checked : box27031_6_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram129_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram223_run box27031_6_gram223_left_eq box27031_6_gram223_right_eq box27031_6_gram224_checked box27031_6_gram297_checked

def box27031_6_gram129 : Tree 12 := .split 0 0x0 0 7 (113219021286510) box27031_6_gram130 box27031_6_gram223
private theorem box27031_6_gram129_checked : box27031_6_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram129_run box27031_6_gram129_left_eq box27031_6_gram129_right_eq box27031_6_gram130_checked box27031_6_gram223_checked

def box27031_6_gram1 : Tree 12 := .split 0 0x0 0 10 (-111771461102994) box27031_6_gram2 box27031_6_gram129
private theorem box27031_6_gram1_checked : box27031_6_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram1_run box27031_6_gram1_left_eq box27031_6_gram1_right_eq box27031_6_gram2_checked box27031_6_gram129_checked

def box27031_6_gram357 : Tree 12 := .split 0 0x0 4 7 (-113219021286511) box27031_6_gram358 box27031_6_gram425
private theorem box27031_6_gram357_checked : box27031_6_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram356_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram357_run box27031_6_gram357_left_eq box27031_6_gram357_right_eq box27031_6_gram358_checked box27031_6_gram425_checked

def box27031_6_gram356 : Tree 12 := .split 0 0x0 0 10 (77433485665106) box27031_6_gram357 box27031_6_gram466
private theorem box27031_6_gram356_checked : box27031_6_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram356_run box27031_6_gram356_left_eq box27031_6_gram356_right_eq box27031_6_gram357_checked box27031_6_gram466_checked

def box27031_6_gram0 : Tree 12 := .split 9 0x42103210213032102130321021303210a083 0 10 (-17168987718944) box27031_6_gram1 box27031_6_gram356
private theorem box27031_6_gram0_checked : box27031_6_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_start = true :=
  Tree.checkToFrom_split_eq box27031_6_gram0_run box27031_6_gram0_left_eq box27031_6_gram0_right_eq box27031_6_gram1_checked box27031_6_gram356_checked

def box27031_6 : CoherenceTree 12 := .box box27031_6_gram0

theorem box27031_6_checked : box27031_6.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27031_6_gram0)
    box27031_6_start_eq box27031_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
