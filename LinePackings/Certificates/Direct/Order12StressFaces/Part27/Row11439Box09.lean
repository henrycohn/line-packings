module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.box11439_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.box11439_9_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.box11439_9_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.box11439_9_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.box11439_9_gram70

/-! # Gram checks for row 11439 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_9_gram6 : Tree 12 := .split 0 0x0 3 5 (-69358615698396) box11439_9_gram7 box11439_9_gram30
private theorem box11439_9_gram6_checked : box11439_9_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram6_run box11439_9_gram6_left_eq box11439_9_gram6_right_eq box11439_9_gram7_checked box11439_9_gram30_checked

def box11439_9_gram5 : Tree 12 := .split 1 0x93a8 0 5 (113417175218204) box11439_9_gram6 box11439_9_gram51
private theorem box11439_9_gram5_checked : box11439_9_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram5_run box11439_9_gram5_left_eq box11439_9_gram5_right_eq box11439_9_gram6_checked box11439_9_gram51_checked

def box11439_9_gram4 : Tree 12 := .split 0 0x0 3 10 (-115399824534878) box11439_9_gram5 box11439_9_gram70
private theorem box11439_9_gram4_checked : box11439_9_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram4_run box11439_9_gram4_left_eq box11439_9_gram4_right_eq box11439_9_gram5_checked box11439_9_gram70_checked

def box11439_9_gram0 : Tree 12 := .split 6 0x213040313270425363724371 3 5 (-115399824534878) box11439_9_gram1 box11439_9_gram4
private theorem box11439_9_gram0_checked : box11439_9_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_start = true :=
  Tree.checkToFrom_split_eq box11439_9_gram0_run box11439_9_gram0_left_eq box11439_9_gram0_right_eq box11439_9_gram1_checked box11439_9_gram4_checked

def box11439_9 : CoherenceTree 12 := .box box11439_9_gram0

theorem box11439_9_checked : box11439_9.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11439_9_gram0)
    box11439_9_start_eq box11439_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
