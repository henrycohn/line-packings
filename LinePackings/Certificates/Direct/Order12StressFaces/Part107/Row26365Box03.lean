module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.box26365_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.box26365_3_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.box26365_3_gram50

/-! # Gram checks for row 26365 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_3_gram1 : Tree 12 := .split 0 0x0 2 4 (-110599128996232) box26365_3_gram2 box26365_3_gram33
private theorem box26365_3_gram1_checked : box26365_3_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram1_run box26365_3_gram1_left_eq box26365_3_gram1_right_eq box26365_3_gram2_checked box26365_3_gram33_checked

def box26365_3_gram0 : Tree 12 := .split 9 0xa3949043b382638160815261806185312160 2 9 (-111046945961444) box26365_3_gram1 box26365_3_gram50
private theorem box26365_3_gram0_checked : box26365_3_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_start = true :=
  Tree.checkToFrom_split_eq box26365_3_gram0_run box26365_3_gram0_left_eq box26365_3_gram0_right_eq box26365_3_gram1_checked box26365_3_gram50_checked

def box26365_3 : CoherenceTree 12 := .box box26365_3_gram0

theorem box26365_3_checked : box26365_3.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box26365_3_gram0)
    box26365_3_start_eq box26365_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
