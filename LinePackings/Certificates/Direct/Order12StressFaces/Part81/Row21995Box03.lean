module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.box21995_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.box21995_3_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.box21995_3_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.box21995_3_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.box21995_3_gram56

/-! # Gram checks for row 21995 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_3_gram13 : Tree 12 := .split 0 0x0 1 11 (87492275760242) box21995_3_gram14 box21995_3_gram35
private theorem box21995_3_gram13_checked : box21995_3_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram13_run box21995_3_gram13_left_eq box21995_3_gram13_right_eq box21995_3_gram14_checked box21995_3_gram35_checked

def box21995_3_gram11 : Tree 12 := .split 0 0x0 0 5 (162140989275806) box21995_3_gram12 box21995_3_gram13
private theorem box21995_3_gram11_checked : box21995_3_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram11_run box21995_3_gram11_left_eq box21995_3_gram11_right_eq box21995_3_gram12_checked box21995_3_gram13_checked

def box21995_3_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (63937605559042) box21995_3_gram2 box21995_3_gram11
private theorem box21995_3_gram1_checked : box21995_3_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram1_run box21995_3_gram1_left_eq box21995_3_gram1_right_eq box21995_3_gram2_checked box21995_3_gram11_checked

def box21995_3_gram0 : Tree 12 := .split 18 0x215321303210215321303210805150212130321071857183738521533251946021303210 1 11 (111046945961443) box21995_3_gram1 box21995_3_gram56
private theorem box21995_3_gram0_checked : box21995_3_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_start = true :=
  Tree.checkToFrom_split_eq box21995_3_gram0_run box21995_3_gram0_left_eq box21995_3_gram0_right_eq box21995_3_gram1_checked box21995_3_gram56_checked

def box21995_3 : CoherenceTree 12 := .box box21995_3_gram0

theorem box21995_3_checked : box21995_3.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21995_3_gram0)
    box21995_3_start_eq box21995_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
