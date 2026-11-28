module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10.box20987_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10.box20987_10_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10.box20987_10_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10.box20987_10_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10.box20987_10_gram50

/-! # Gram checks for row 20987 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_10_gram40 : Tree 12 := .split 2 0x73647640 0 11 (172881648545306) box20987_10_gram41 box20987_10_gram50
private theorem box20987_10_gram40_checked : box20987_10_gram40.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram40_run box20987_10_gram40_left_eq box20987_10_gram40_right_eq box20987_10_gram41_checked box20987_10_gram50_checked

def box20987_10_gram38 : Tree 12 := .split 0 0x0 0 7 (79498455709666) box20987_10_gram39 box20987_10_gram40
private theorem box20987_10_gram38_checked : box20987_10_gram38.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram38_run box20987_10_gram38_left_eq box20987_10_gram38_right_eq box20987_10_gram39_checked box20987_10_gram40_checked

def box20987_10_gram16 : Tree 12 := .split 9 0x502121303210215332102153703221303210 0 11 (137911618975839) box20987_10_gram17 box20987_10_gram38
private theorem box20987_10_gram16_checked : box20987_10_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram16_run box20987_10_gram16_left_eq box20987_10_gram16_right_eq box20987_10_gram17_checked box20987_10_gram38_checked

def box20987_10_gram0 : Tree 12 := .split 6 0xb47565435471853163406310 0 11 (67971559836905) box20987_10_gram1 box20987_10_gram16
private theorem box20987_10_gram0_checked : box20987_10_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_start = true :=
  Tree.checkToFrom_split_eq box20987_10_gram0_run box20987_10_gram0_left_eq box20987_10_gram0_right_eq box20987_10_gram1_checked box20987_10_gram16_checked

def box20987_10 : CoherenceTree 12 := .box box20987_10_gram0

theorem box20987_10_checked : box20987_10.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box20987_10_gram0)
    box20987_10_start_eq box20987_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
