module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05.box20987_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05.box20987_5_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05.box20987_5_gram38

/-! # Gram checks for row 20987 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_5_gram16 : Tree 12 := .split 3 0x703232102153 0 11 (133450242065180) box20987_5_gram17 box20987_5_gram38
private theorem box20987_5_gram16_checked : box20987_5_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram16_run box20987_5_gram16_left_eq box20987_5_gram16_right_eq box20987_5_gram17_checked box20987_5_gram38_checked

def box20987_5_gram0 : Tree 12 := .split 5 0x5471b475b27385316310 0 11 (60895985550250) box20987_5_gram1 box20987_5_gram16
private theorem box20987_5_gram0_checked : box20987_5_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_start = true :=
  Tree.checkToFrom_split_eq box20987_5_gram0_run box20987_5_gram0_left_eq box20987_5_gram0_right_eq box20987_5_gram1_checked box20987_5_gram16_checked

def box20987_5 : CoherenceTree 12 := .box box20987_5_gram0

theorem box20987_5_checked : box20987_5.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box20987_5_gram0)
    box20987_5_start_eq box20987_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
