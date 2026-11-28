module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.box20987_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.box20987_7_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.box20987_7_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.box20987_7_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.box20987_7_gram50

/-! # Gram checks for row 20987 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_7_gram40 : Tree 12 := .split 2 0xb3757640 0 11 (170556452282509) box20987_7_gram41 box20987_7_gram50
private theorem box20987_7_gram40_checked : box20987_7_gram40.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram40_run box20987_7_gram40_left_eq box20987_7_gram40_right_eq box20987_7_gram41_checked box20987_7_gram50_checked

def box20987_7_gram38 : Tree 12 := .split 1 0xb640 0 7 (78598446219457) box20987_7_gram39 box20987_7_gram40
private theorem box20987_7_gram38_checked : box20987_7_gram38.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram38_run box20987_7_gram38_left_eq box20987_7_gram38_right_eq box20987_7_gram39_checked box20987_7_gram40_checked

def box20987_7_gram16 : Tree 12 := .split 13 0x7032321021535021213032102153654321303210215321303210 0 11 (134369534171043) box20987_7_gram17 box20987_7_gram38
private theorem box20987_7_gram16_checked : box20987_7_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram16_run box20987_7_gram16_left_eq box20987_7_gram16_right_eq box20987_7_gram17_checked box20987_7_gram38_checked

def box20987_7_gram0 : Tree 12 := .split 9 0x2153547121303210b475b273853163406310 0 11 (61995697948110) box20987_7_gram1 box20987_7_gram16
private theorem box20987_7_gram0_checked : box20987_7_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_start = true :=
  Tree.checkToFrom_split_eq box20987_7_gram0_run box20987_7_gram0_left_eq box20987_7_gram0_right_eq box20987_7_gram1_checked box20987_7_gram16_checked

def box20987_7 : CoherenceTree 12 := .box box20987_7_gram0

theorem box20987_7_checked : box20987_7.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box20987_7_gram0)
    box20987_7_start_eq box20987_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
