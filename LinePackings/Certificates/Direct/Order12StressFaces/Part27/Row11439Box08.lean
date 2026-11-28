module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.box11439_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.box11439_8_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.box11439_8_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.box11439_8_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.box11439_8_gram70

/-! # Gram checks for row 11439 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_8_gram6 : Tree 12 := .split 0 0x0 3 5 (-68451477373796) box11439_8_gram7 box11439_8_gram30
private theorem box11439_8_gram6_checked : box11439_8_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram6_run box11439_8_gram6_left_eq box11439_8_gram6_right_eq box11439_8_gram7_checked box11439_8_gram30_checked

def box11439_8_gram5 : Tree 12 := .split 0 0x0 0 5 (113305408813951) box11439_8_gram6 box11439_8_gram51
private theorem box11439_8_gram5_checked : box11439_8_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram5_run box11439_8_gram5_left_eq box11439_8_gram5_right_eq box11439_8_gram6_checked box11439_8_gram51_checked

def box11439_8_gram4 : Tree 12 := .split 0 0x0 3 10 (-114671920349500) box11439_8_gram5 box11439_8_gram70
private theorem box11439_8_gram4_checked : box11439_8_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram4_run box11439_8_gram4_left_eq box11439_8_gram4_right_eq box11439_8_gram5_checked box11439_8_gram70_checked

def box11439_8_gram0 : Tree 12 := .split 5 0x40312130425363724371 3 5 (-114671920349500) box11439_8_gram1 box11439_8_gram4
private theorem box11439_8_gram0_checked : box11439_8_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_start = true :=
  Tree.checkToFrom_split_eq box11439_8_gram0_run box11439_8_gram0_left_eq box11439_8_gram0_right_eq box11439_8_gram1_checked box11439_8_gram4_checked

def box11439_8 : CoherenceTree 12 := .box box11439_8_gram0

theorem box11439_8_checked : box11439_8.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11439_8_gram0)
    box11439_8_start_eq box11439_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
