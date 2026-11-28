module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.box20987_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.box20987_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.box20987_11_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.box20987_11_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.box20987_11_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.box20987_11_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.box20987_11_gram50

/-! # Gram checks for row 20987 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_11_gram19 : Tree 12 := .split 2 0x73647640 0 11 (104541206213677) box20987_11_gram20 box20987_11_gram29
private theorem box20987_11_gram19_checked : box20987_11_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_11_gram19_run box20987_11_gram19_left_eq box20987_11_gram19_right_eq box20987_11_gram20_checked box20987_11_gram29_checked

def box20987_11_gram17 : Tree 12 := .split 0 0x0 0 7 (79807585442340) box20987_11_gram18 box20987_11_gram19
private theorem box20987_11_gram17_checked : box20987_11_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_11_gram17_run box20987_11_gram17_left_eq box20987_11_gram17_right_eq box20987_11_gram18_checked box20987_11_gram19_checked

def box20987_11_gram40 : Tree 12 := .split 2 0x73647640 0 11 (173661144752363) box20987_11_gram41 box20987_11_gram50
private theorem box20987_11_gram40_checked : box20987_11_gram40.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box20987_11_gram40_run box20987_11_gram40_left_eq box20987_11_gram40_right_eq box20987_11_gram41_checked box20987_11_gram50_checked

def box20987_11_gram38 : Tree 12 := .split 0 0x0 0 7 (79807585442340) box20987_11_gram39 box20987_11_gram40
private theorem box20987_11_gram38_checked : box20987_11_gram38.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box20987_11_gram38_run box20987_11_gram38_left_eq box20987_11_gram38_right_eq box20987_11_gram39_checked box20987_11_gram40_checked

def box20987_11_gram16 : Tree 12 := .split 16 0x5021213032102153213032102153703221303210215321303210215321303210 0 11 (139101175483020) box20987_11_gram17 box20987_11_gram38
private theorem box20987_11_gram16_checked : box20987_11_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_11_gram16_run box20987_11_gram16_left_eq box20987_11_gram16_right_eq box20987_11_gram17_checked box20987_11_gram38_checked

def box20987_11_gram0 : Tree 12 := .split 6 0xb47565435471853163406310 0 11 (69981236944334) box20987_11_gram1 box20987_11_gram16
private theorem box20987_11_gram0_checked : box20987_11_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_start = true :=
  Tree.checkToFrom_split_eq box20987_11_gram0_run box20987_11_gram0_left_eq box20987_11_gram0_right_eq box20987_11_gram1_checked box20987_11_gram16_checked

def box20987_11 : CoherenceTree 12 := .box box20987_11_gram0

theorem box20987_11_checked : box20987_11.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box20987_11_gram0)
    box20987_11_start_eq box20987_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
