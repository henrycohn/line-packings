module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.box20987_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.box20987_8_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.box20987_8_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.box20987_8_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.box20987_8_gram50

/-! # Gram checks for row 20987 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_8_gram40 : Tree 12 := .split 2 0xb3757640 0 11 (171332006005442) box20987_8_gram41 box20987_8_gram50
private theorem box20987_8_gram40_checked : box20987_8_gram40.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram40_run box20987_8_gram40_left_eq box20987_8_gram40_right_eq box20987_8_gram41_checked box20987_8_gram50_checked

def box20987_8_gram38 : Tree 12 := .split 0 0x0 0 7 (78893965651621) box20987_8_gram39 box20987_8_gram40
private theorem box20987_8_gram38_checked : box20987_8_gram38.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram38_run box20987_8_gram38_left_eq box20987_8_gram38_right_eq box20987_8_gram39_checked box20987_8_gram40_checked

def box20987_8_gram16 : Tree 12 := .split 6 0x654370325021213032102153 0 11 (135551205709977) box20987_8_gram17 box20987_8_gram38
private theorem box20987_8_gram16_checked : box20987_8_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram16_run box20987_8_gram16_left_eq box20987_8_gram16_right_eq box20987_8_gram17_checked box20987_8_gram38_checked

def box20987_8_gram0 : Tree 12 := .split 7 0x21305471b475b273853163406310 0 11 (63989605119047) box20987_8_gram1 box20987_8_gram16
private theorem box20987_8_gram0_checked : box20987_8_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_start = true :=
  Tree.checkToFrom_split_eq box20987_8_gram0_run box20987_8_gram0_left_eq box20987_8_gram0_right_eq box20987_8_gram1_checked box20987_8_gram16_checked

def box20987_8 : CoherenceTree 12 := .box box20987_8_gram0

theorem box20987_8_checked : box20987_8.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box20987_8_gram0)
    box20987_8_start_eq box20987_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
