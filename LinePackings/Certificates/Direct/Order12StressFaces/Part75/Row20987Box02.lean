module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box02.box20987_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box02.box20987_2_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box02.box20987_2_gram30

/-! # Gram checks for row 20987 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_2_gram14 : Tree 12 := .split 15 0x705454105021213032102153703221303210215321303210215321303210 0 11 (132551900817999) box20987_2_gram15 box20987_2_gram30
private theorem box20987_2_gram14_checked : box20987_2_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram14_run box20987_2_gram14_left_eq box20987_2_gram14_right_eq box20987_2_gram15_checked box20987_2_gram30_checked

def box20987_2_gram0 : Tree 12 := .split 7 0x5471b47542532153853163406310 0 11 (60207610776687) box20987_2_gram1 box20987_2_gram14
private theorem box20987_2_gram0_checked : box20987_2_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_start = true :=
  Tree.checkToFrom_split_eq box20987_2_gram0_run box20987_2_gram0_left_eq box20987_2_gram0_right_eq box20987_2_gram1_checked box20987_2_gram14_checked

def box20987_2 : CoherenceTree 12 := .box box20987_2_gram0

theorem box20987_2_checked : box20987_2.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box20987_2_gram0)
    box20987_2_start_eq box20987_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
