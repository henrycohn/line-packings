module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07.box22007_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07.box22007_7_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07.box22007_7_gram22

/-! # Gram checks for row 22007 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_7_gram4 : Tree 12 := .split 2 0x21303210 1 2 (81964125018628) box22007_7_gram5 box22007_7_gram22
private theorem box22007_7_gram4_checked : box22007_7_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram4_run box22007_7_gram4_left_eq box22007_7_gram4_right_eq box22007_7_gram5_checked box22007_7_gram22_checked

def box22007_7_gram0 : Tree 12 := .split 4 0x7094853174909460 0 7 (147045806991948) box22007_7_gram1 box22007_7_gram4
private theorem box22007_7_gram0_checked : box22007_7_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_start = true :=
  Tree.checkToFrom_split_eq box22007_7_gram0_run box22007_7_gram0_left_eq box22007_7_gram0_right_eq box22007_7_gram1_checked box22007_7_gram4_checked

def box22007_7 : CoherenceTree 12 := .box box22007_7_gram0

theorem box22007_7_checked : box22007_7.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22007_7_gram0)
    box22007_7_start_eq box22007_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
