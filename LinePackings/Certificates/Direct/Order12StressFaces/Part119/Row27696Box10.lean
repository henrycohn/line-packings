module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.box27696_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.box27696_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.box27696_10_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.box27696_10_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.box27696_10_gram42

/-! # Gram checks for row 27696 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27696_10_gram6 : Tree 12 := .split 2 0xa8b7b397 6 7 (61556675618417) box27696_10_gram7 box27696_10_gram18
private theorem box27696_10_gram6_checked : box27696_10_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram6_run box27696_10_gram6_left_eq box27696_10_gram6_right_eq box27696_10_gram7_checked box27696_10_gram18_checked

def box27696_10_gram5 : Tree 12 := .split 1 0x7386 7 11 (-68218519866506) box27696_10_gram6 box27696_10_gram41
private theorem box27696_10_gram5_checked : box27696_10_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram5_run box27696_10_gram5_left_eq box27696_10_gram5_right_eq box27696_10_gram6_checked box27696_10_gram41_checked

def box27696_10_gram4 : Tree 12 := .split 0 0x0 6 7 (97617380831736) box27696_10_gram5 box27696_10_gram42
private theorem box27696_10_gram4_checked : box27696_10_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram4_run box27696_10_gram4_left_eq box27696_10_gram4_right_eq box27696_10_gram5_checked box27696_10_gram42_checked

def box27696_10_gram0 : Tree 12 := .split 4 0x7395618485638531 7 11 (-110941069327914) box27696_10_gram1 box27696_10_gram4
private theorem box27696_10_gram0_checked : box27696_10_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_start = true :=
  Tree.checkToFrom_split_eq box27696_10_gram0_run box27696_10_gram0_left_eq box27696_10_gram0_right_eq box27696_10_gram1_checked box27696_10_gram4_checked

def box27696_10 : CoherenceTree 12 := .box box27696_10_gram0

theorem box27696_10_checked : box27696_10.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27696_10_gram0)
    box27696_10_start_eq box27696_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
