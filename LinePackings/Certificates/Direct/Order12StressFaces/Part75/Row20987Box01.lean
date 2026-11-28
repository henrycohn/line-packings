module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01.box20987_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01.box20987_1_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01.box20987_1_gram28

/-! # Gram checks for row 20987 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_1_gram14 : Tree 12 := .split 12 0x705454107032502121303210215321303210215321303210 0 11 (132490185994523) box20987_1_gram15 box20987_1_gram28
private theorem box20987_1_gram14_checked : box20987_1_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram14_run box20987_1_gram14_left_eq box20987_1_gram14_right_eq box20987_1_gram15_checked box20987_1_gram28_checked

def box20987_1_gram0 : Tree 12 := .split 11 0x547121303210b4754253215385313260634021306310 0 11 (60453617036667) box20987_1_gram1 box20987_1_gram14
private theorem box20987_1_gram0_checked : box20987_1_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_start = true :=
  Tree.checkToFrom_split_eq box20987_1_gram0_run box20987_1_gram0_left_eq box20987_1_gram0_right_eq box20987_1_gram1_checked box20987_1_gram14_checked

def box20987_1 : CoherenceTree 12 := .box box20987_1_gram0

theorem box20987_1_checked : box20987_1.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box20987_1_gram0)
    box20987_1_start_eq box20987_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
