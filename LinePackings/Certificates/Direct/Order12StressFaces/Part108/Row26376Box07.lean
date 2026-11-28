module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.box26376_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.box26376_7_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.box26376_7_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.box26376_7_gram12

/-! # Gram checks for row 26376 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26376_7_gram8 : Tree 12 := .split 2 0xba81b041 3 11 (-62434312784566) box26376_7_gram9 box26376_7_gram12
private theorem box26376_7_gram8_checked : box26376_7_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_7_gram8_run box26376_7_gram8_left_eq box26376_7_gram8_right_eq box26376_7_gram9_checked box26376_7_gram12_checked

def box26376_7_gram4 : Tree 12 := .split 0 0x0 1 11 (84520455592810) box26376_7_gram5 box26376_7_gram8
private theorem box26376_7_gram4_checked : box26376_7_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_7_gram4_run box26376_7_gram4_left_eq box26376_7_gram4_right_eq box26376_7_gram5_checked box26376_7_gram8_checked

def box26376_7_gram0 : Tree 12 := .split 3 0xb3959043a651 3 11 (-103722024096352) box26376_7_gram1 box26376_7_gram4
private theorem box26376_7_gram0_checked : box26376_7_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_start = true :=
  Tree.checkToFrom_split_eq box26376_7_gram0_run box26376_7_gram0_left_eq box26376_7_gram0_right_eq box26376_7_gram1_checked box26376_7_gram4_checked

def box26376_7 : CoherenceTree 12 := .box box26376_7_gram0

theorem box26376_7_checked : box26376_7.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26376_7_gram0)
    box26376_7_start_eq box26376_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
