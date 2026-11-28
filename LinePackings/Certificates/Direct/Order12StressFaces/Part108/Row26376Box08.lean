module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08.box26376_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08.box26376_8_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08.box26376_8_gram10

/-! # Gram checks for row 26376 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26376_8_gram4 : Tree 12 := .split 0 0x0 1 11 (85044692290696) box26376_8_gram5 box26376_8_gram10
private theorem box26376_8_gram4_checked : box26376_8_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram4_run box26376_8_gram4_left_eq box26376_8_gram4_right_eq box26376_8_gram5_checked box26376_8_gram10_checked

def box26376_8_gram0 : Tree 12 := .split 2 0xb3959043 3 11 (-103821683281858) box26376_8_gram1 box26376_8_gram4
private theorem box26376_8_gram0_checked : box26376_8_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_start = true :=
  Tree.checkToFrom_split_eq box26376_8_gram0_run box26376_8_gram0_left_eq box26376_8_gram0_right_eq box26376_8_gram1_checked box26376_8_gram4_checked

def box26376_8 : CoherenceTree 12 := .box box26376_8_gram0

theorem box26376_8_checked : box26376_8.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26376_8_gram0)
    box26376_8_start_eq box26376_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
