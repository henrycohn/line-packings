module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.box19921_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.box19921_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.box19921_14_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.box19921_14_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.box19921_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.box19921_14_gram62

/-! # Gram checks for row 19921 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19921_14_gram14 : Tree 12 := .split 0 0x0 1 11 (104467474096286) box19921_14_gram15 box19921_14_gram34
private theorem box19921_14_gram14_checked : box19921_14_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram14_run box19921_14_gram14_left_eq box19921_14_gram14_right_eq box19921_14_gram15_checked box19921_14_gram34_checked

def box19921_14_gram4 : Tree 12 := .split 11 0x87b3a5b3b3a7b073a3b7b3a7a532a3b7b3a772a3a3b7 1 11 (93654743833775) box19921_14_gram5 box19921_14_gram14
private theorem box19921_14_gram4_checked : box19921_14_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram4_run box19921_14_gram4_left_eq box19921_14_gram4_right_eq box19921_14_gram5_checked box19921_14_gram14_checked

def box19921_14_gram3 : Tree 12 := .split 0 0x0 3 11 (-88572228130114) box19921_14_gram4 box19921_14_gram45
private theorem box19921_14_gram3_checked : box19921_14_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram3_run box19921_14_gram3_left_eq box19921_14_gram3_right_eq box19921_14_gram4_checked box19921_14_gram45_checked

def box19921_14_gram1 : Tree 12 := .split 11 0x50212130321021533210615221303210215332102153 1 11 (72029283308753) box19921_14_gram2 box19921_14_gram3
private theorem box19921_14_gram1_checked : box19921_14_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram1_run box19921_14_gram1_left_eq box19921_14_gram1_right_eq box19921_14_gram2_checked box19921_14_gram3_checked

def box19921_14_gram0 : Tree 12 := .split 17 0xb3a7a3b7b3a7b265435142517051502121303210b3a8215365b25471437121303210 1 11 (115280204358797) box19921_14_gram1 box19921_14_gram62
private theorem box19921_14_gram0_checked : box19921_14_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_start = true :=
  Tree.checkToFrom_split_eq box19921_14_gram0_run box19921_14_gram0_left_eq box19921_14_gram0_right_eq box19921_14_gram1_checked box19921_14_gram62_checked

def box19921_14 : CoherenceTree 12 := .box box19921_14_gram0

theorem box19921_14_checked : box19921_14.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box19921_14_gram0)
    box19921_14_start_eq box19921_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
