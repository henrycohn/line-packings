module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box03.box27689_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box03.box27689_3_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box03.box27689_3_gram42

/-! # Gram checks for row 27689 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_3_gram4 : Tree 12 := .split 0 0x0 3 7 (113378073571005) box27689_3_gram5 box27689_3_gram42
private theorem box27689_3_gram4_checked : box27689_3_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram4_run box27689_3_gram4_left_eq box27689_3_gram4_right_eq box27689_3_gram5_checked box27689_3_gram42_checked

def box27689_3_gram0 : Tree 12 := .split 10 0x321076b221303210b27664b797b4439021303210 1 7 (-111046945961444) box27689_3_gram1 box27689_3_gram4
private theorem box27689_3_gram0_checked : box27689_3_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_start = true :=
  Tree.checkToFrom_split_eq box27689_3_gram0_run box27689_3_gram0_left_eq box27689_3_gram0_right_eq box27689_3_gram1_checked box27689_3_gram4_checked

def box27689_3 : CoherenceTree 12 := .box box27689_3_gram0

theorem box27689_3_checked : box27689_3.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27689_3_gram0)
    box27689_3_start_eq box27689_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
