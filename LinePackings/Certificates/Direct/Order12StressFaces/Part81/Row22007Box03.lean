module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03.box22007_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03.box22007_3_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03.box22007_3_gram18

/-! # Gram checks for row 22007 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_3_gram4 : Tree 12 := .split 2 0x21302153 1 2 (78904284245927) box22007_3_gram5 box22007_3_gram18
private theorem box22007_3_gram4_checked : box22007_3_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_3_gram4_run box22007_3_gram4_left_eq box22007_3_gram4_right_eq box22007_3_gram5_checked box22007_3_gram18_checked

def box22007_3_gram0 : Tree 12 := .split 3 0x853174909460 0 7 (152785594468157) box22007_3_gram1 box22007_3_gram4
private theorem box22007_3_gram0_checked : box22007_3_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_start = true :=
  Tree.checkToFrom_split_eq box22007_3_gram0_run box22007_3_gram0_left_eq box22007_3_gram0_right_eq box22007_3_gram1_checked box22007_3_gram4_checked

def box22007_3 : CoherenceTree 12 := .box box22007_3_gram0

theorem box22007_3_checked : box22007_3.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box22007_3_gram0)
    box22007_3_start_eq box22007_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
