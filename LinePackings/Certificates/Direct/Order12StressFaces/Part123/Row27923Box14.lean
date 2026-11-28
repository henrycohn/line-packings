module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.box27923_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.box27923_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.box27923_14_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.box27923_14_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.box27923_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.box27923_14_gram32

/-! # Gram checks for row 27923 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_14_gram10 : Tree 12 := .split 6 0x928382735021213082713271 3 7 (97850110180808) box27923_14_gram11 box27923_14_gram24
private theorem box27923_14_gram10_checked : box27923_14_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box27923_14_gram10_run box27923_14_gram10_left_eq box27923_14_gram10_right_eq box27923_14_gram11_checked box27923_14_gram24_checked

def box27923_14_gram9 : Tree 12 := .split 0 0x0 1 7 (-70685750562920) box27923_14_gram10 box27923_14_gram31
private theorem box27923_14_gram9_checked : box27923_14_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27923_14_gram9_run box27923_14_gram9_left_eq box27923_14_gram9_right_eq box27923_14_gram10_checked box27923_14_gram31_checked

def box27923_14_gram3 : Tree 12 := .split 0 0x0 3 7 (76139246397430) box27923_14_gram4 box27923_14_gram9
private theorem box27923_14_gram3_checked : box27923_14_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27923_14_gram3_run box27923_14_gram3_left_eq box27923_14_gram3_right_eq box27923_14_gram4_checked box27923_14_gram9_checked

def box27923_14_gram1 : Tree 12 := .split 0 0x0 1 7 (-112593138867130) box27923_14_gram2 box27923_14_gram3
private theorem box27923_14_gram1_checked : box27923_14_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27923_14_gram1_run box27923_14_gram1_left_eq box27923_14_gram1_right_eq box27923_14_gram2_checked box27923_14_gram3_checked

def box27923_14_gram0 : Tree 12 := .split 5 0x71903210b15270522150 3 7 (119560973964187) box27923_14_gram1 box27923_14_gram32
private theorem box27923_14_gram0_checked : box27923_14_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_start = true :=
  Tree.checkToFrom_split_eq box27923_14_gram0_run box27923_14_gram0_left_eq box27923_14_gram0_right_eq box27923_14_gram1_checked box27923_14_gram32_checked

def box27923_14 : CoherenceTree 12 := .box box27923_14_gram0

theorem box27923_14_checked : box27923_14.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27923_14_gram0)
    box27923_14_start_eq box27923_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
