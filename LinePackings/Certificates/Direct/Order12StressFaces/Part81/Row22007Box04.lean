module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.box22007_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.box22007_4_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.box22007_4_gram20

/-! # Gram checks for row 22007 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_4_gram4 : Tree 12 := .split 0 0x0 1 2 (79665673173824) box22007_4_gram5 box22007_4_gram20
private theorem box22007_4_gram4_checked : box22007_4_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram4_run box22007_4_gram4_left_eq box22007_4_gram4_right_eq box22007_4_gram5_checked box22007_4_gram20_checked

def box22007_4_gram0 : Tree 12 := .split 13 0x2153213032107064215321303210215385317490946021303210 0 7 (152033324526219) box22007_4_gram1 box22007_4_gram4
private theorem box22007_4_gram0_checked : box22007_4_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_start = true :=
  Tree.checkToFrom_split_eq box22007_4_gram0_run box22007_4_gram0_left_eq box22007_4_gram0_right_eq box22007_4_gram1_checked box22007_4_gram4_checked

def box22007_4 : CoherenceTree 12 := .box box22007_4_gram0

theorem box22007_4_checked : box22007_4.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box22007_4_gram0)
    box22007_4_start_eq box22007_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
