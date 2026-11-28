module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.box27689_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.box27689_6_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.box27689_6_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.box27689_6_gram60

/-! # Gram checks for row 27689 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_6_gram5 : Tree 12 := .split 0 0x0 1 7 (-66641564686245) box27689_6_gram6 box27689_6_gram29
private theorem box27689_6_gram5_checked : box27689_6_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram5_run box27689_6_gram5_left_eq box27689_6_gram5_right_eq box27689_6_gram6_checked box27689_6_gram29_checked

def box27689_6_gram4 : Tree 12 := .split 0 0x0 3 7 (115447380884958) box27689_6_gram5 box27689_6_gram60
private theorem box27689_6_gram4_checked : box27689_6_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram4_run box27689_6_gram4_left_eq box27689_6_gram4_right_eq box27689_6_gram5_checked box27689_6_gram60_checked

def box27689_6_gram0 : Tree 12 := .split 12 0x321076b221303210b27676b2213032106487b27643902130 1 7 (-113219021286511) box27689_6_gram1 box27689_6_gram4
private theorem box27689_6_gram0_checked : box27689_6_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_start = true :=
  Tree.checkToFrom_split_eq box27689_6_gram0_run box27689_6_gram0_left_eq box27689_6_gram0_right_eq box27689_6_gram1_checked box27689_6_gram4_checked

def box27689_6 : CoherenceTree 12 := .box box27689_6_gram0

theorem box27689_6_checked : box27689_6.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27689_6_gram0)
    box27689_6_start_eq box27689_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
