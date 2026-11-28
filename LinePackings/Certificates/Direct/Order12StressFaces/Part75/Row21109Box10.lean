module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.box21109_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.box21109_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.box21109_10_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.box21109_10_gram40

/-! # Gram checks for row 21109 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21109_10_gram34 : Tree 12 := .split 15 0x213032107642423121304210321021303210213032102130321021303210 0 7 (175965778950451) box21109_10_gram35 box21109_10_gram40
private theorem box21109_10_gram34_checked : box21109_10_gram34.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram34_run box21109_10_gram34_left_eq box21109_10_gram34_right_eq box21109_10_gram35_checked box21109_10_gram40_checked

def box21109_10_gram4 : Tree 12 := .split 0 0x0 1 2 (86627610970558) box21109_10_gram5 box21109_10_gram34
private theorem box21109_10_gram4_checked : box21109_10_gram4.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_10_gram4_run box21109_10_gram4_left_eq box21109_10_gram4_right_eq box21109_10_gram5_checked box21109_10_gram34_checked

def box21109_10_gram0 : Tree 12 := .split 21 0x804384535481845354105432502121303210215321303210748573859875847542532153904363103210 0 7 (142971572065329) box21109_10_gram1 box21109_10_gram4
private theorem box21109_10_gram0_checked : box21109_10_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_start = true :=
  Tree.checkToFrom_split_eq box21109_10_gram0_run box21109_10_gram0_left_eq box21109_10_gram0_right_eq box21109_10_gram1_checked box21109_10_gram4_checked

def box21109_10 : CoherenceTree 12 := .box box21109_10_gram0

theorem box21109_10_checked : box21109_10.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21109_10_gram0)
    box21109_10_start_eq box21109_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
