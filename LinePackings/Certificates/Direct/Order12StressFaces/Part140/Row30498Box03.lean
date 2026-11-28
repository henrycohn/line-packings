module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.box30498_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.box30498_3_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.box30498_3_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.box30498_3_gram50

/-! # Gram checks for row 30498 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_3_gram11 : Tree 12 := .split 0 0x0 2 10 (-63937605559043) box30498_3_gram12 box30498_3_gram45
private theorem box30498_3_gram11_checked : box30498_3_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram11_run box30498_3_gram11_left_eq box30498_3_gram11_right_eq box30498_3_gram12_checked box30498_3_gram45_checked

def box30498_3_gram10 : Tree 12 := .split 0 0x0 5 10 (101299225974199) box30498_3_gram11 box30498_3_gram50
private theorem box30498_3_gram10_checked : box30498_3_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram10_run box30498_3_gram10_left_eq box30498_3_gram10_right_eq box30498_3_gram11_checked box30498_3_gram50_checked

def box30498_3_gram0 : Tree 12 := .split 1 0x9574 2 10 (-111046945961444) box30498_3_gram1 box30498_3_gram10
private theorem box30498_3_gram0_checked : box30498_3_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_start = true :=
  Tree.checkToFrom_split_eq box30498_3_gram0_run box30498_3_gram0_left_eq box30498_3_gram0_right_eq box30498_3_gram1_checked box30498_3_gram10_checked

def box30498_3 : CoherenceTree 12 := .box box30498_3_gram0

theorem box30498_3_checked : box30498_3.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30498_3_gram0)
    box30498_3_start_eq box30498_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
