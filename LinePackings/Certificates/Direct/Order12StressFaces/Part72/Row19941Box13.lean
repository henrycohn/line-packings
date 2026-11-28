module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.box19941_13_gram234

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_13_gram17 : Tree 12 := .split 0 0x0 1 11 (43826215105809) box19941_13_gram18 box19941_13_gram53
private theorem box19941_13_gram17_checked : box19941_13_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram17_run box19941_13_gram17_left_eq box19941_13_gram17_right_eq box19941_13_gram18_checked box19941_13_gram53_checked

def box19941_13_gram16 : Tree 12 := .split 0 0x0 4 11 (67047317874557) box19941_13_gram17 box19941_13_gram88
private theorem box19941_13_gram16_checked : box19941_13_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram16_run box19941_13_gram16_left_eq box19941_13_gram16_right_eq box19941_13_gram17_checked box19941_13_gram88_checked

def box19941_13_gram4 : Tree 12 := .split 0 0x0 3 11 (-159931728949548) box19941_13_gram5 box19941_13_gram16
private theorem box19941_13_gram4_checked : box19941_13_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram4_run box19941_13_gram4_left_eq box19941_13_gram4_right_eq box19941_13_gram5_checked box19941_13_gram16_checked

def box19941_13_gram109 : Tree 12 := .split 2 0xb051b731 4 11 (43826215105809) box19941_13_gram110 box19941_13_gram121
private theorem box19941_13_gram109_checked : box19941_13_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram108_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram109_run box19941_13_gram109_left_eq box19941_13_gram109_right_eq box19941_13_gram110_checked box19941_13_gram121_checked

def box19941_13_gram108 : Tree 12 := .split 0 0x0 1 11 (90268420643304) box19941_13_gram109 box19941_13_gram132
private theorem box19941_13_gram108_checked : box19941_13_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram108_run box19941_13_gram108_left_eq box19941_13_gram108_right_eq box19941_13_gram109_checked box19941_13_gram132_checked

def box19941_13_gram106 : Tree 12 := .split 0 0x0 3 11 (-138734995149208) box19941_13_gram107 box19941_13_gram108
private theorem box19941_13_gram106_checked : box19941_13_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram106_run box19941_13_gram106_left_eq box19941_13_gram106_right_eq box19941_13_gram107_checked box19941_13_gram108_checked

def box19941_13_gram105 : Tree 12 := .split 1 0xb731 4 11 (67047317874557) box19941_13_gram106 box19941_13_gram135
private theorem box19941_13_gram105_checked : box19941_13_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram105_run box19941_13_gram105_left_eq box19941_13_gram105_right_eq box19941_13_gram106_checked box19941_13_gram135_checked

def box19941_13_gram3 : Tree 12 := .split 0 0x0 1 11 (67047317874557) box19941_13_gram4 box19941_13_gram105
private theorem box19941_13_gram3_checked : box19941_13_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram3_run box19941_13_gram3_left_eq box19941_13_gram3_right_eq box19941_13_gram4_checked box19941_13_gram105_checked

def box19941_13_gram2 : Tree 12 := .split 1 0x93b8 4 11 (113489523412052) box19941_13_gram3 box19941_13_gram140
private theorem box19941_13_gram2_checked : box19941_13_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram2_run box19941_13_gram2_left_eq box19941_13_gram2_right_eq box19941_13_gram3_checked box19941_13_gram140_checked

def box19941_13_gram155 : Tree 12 := .split 1 0xb083 4 11 (113489523412052) box19941_13_gram156 box19941_13_gram207
private theorem box19941_13_gram155_checked : box19941_13_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram155_run box19941_13_gram155_left_eq box19941_13_gram155_right_eq box19941_13_gram156_checked box19941_13_gram207_checked

def box19941_13_gram1 : Tree 12 := .split 24 0x657163204210321061532153213061203210215382302130321021536052703260325021213032107253215321303210 3 11 (-113489523412053) box19941_13_gram2 box19941_13_gram155
private theorem box19941_13_gram1_checked : box19941_13_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram1_run box19941_13_gram1_left_eq box19941_13_gram1_right_eq box19941_13_gram2_checked box19941_13_gram155_checked

def box19941_13_gram0 : Tree 12 := .split 22 0x2153213032102153213032102153213032102153213032102153213032102153213032102153325175312130 1 11 (113489523412052) box19941_13_gram1 box19941_13_gram234
private theorem box19941_13_gram0_checked : box19941_13_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_start = true :=
  Tree.checkToFrom_split_eq box19941_13_gram0_run box19941_13_gram0_left_eq box19941_13_gram0_right_eq box19941_13_gram1_checked box19941_13_gram234_checked

def box19941_13 : CoherenceTree 12 := .box box19941_13_gram0

theorem box19941_13_checked : box19941_13.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (206189216533576, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (206189216533576, 206373934487043)) (t := box19941_13_gram0)
    box19941_13_start_eq box19941_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
