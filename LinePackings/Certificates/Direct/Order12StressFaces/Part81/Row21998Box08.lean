module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.box21998_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.box21998_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.box21998_8_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.box21998_8_gram34

/-! # Gram checks for row 21998 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_8_gram3 : Tree 12 := .split 0 0x0 0 8 (161973164625161) box21998_8_gram4 box21998_8_gram11
private theorem box21998_8_gram3_checked : box21998_8_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram3_run box21998_8_gram3_left_eq box21998_8_gram3_right_eq box21998_8_gram4_checked box21998_8_gram11_checked

def box21998_8_gram2 : Tree 12 := .split 21 0x71205021213032102153321021303210b253215321303210215321303210215321303210215321303210 2 8 (111787299014838) box21998_8_gram3 box21998_8_gram34
private theorem box21998_8_gram2_checked : box21998_8_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram2_run box21998_8_gram2_left_eq box21998_8_gram2_right_eq box21998_8_gram3_checked box21998_8_gram34_checked

def box21998_8_gram0 : Tree 12 := .split 20 0x21303210215321303210b253215321303210215321303210215321303210b0932153853121303210 0 8 (116833522949415) box21998_8_gram1 box21998_8_gram2
private theorem box21998_8_gram0_checked : box21998_8_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_start = true :=
  Tree.checkToFrom_split_eq box21998_8_gram0_run box21998_8_gram0_left_eq box21998_8_gram0_right_eq box21998_8_gram1_checked box21998_8_gram2_checked

def box21998_8 : CoherenceTree 12 := .box box21998_8_gram0

theorem box21998_8_checked : box21998_8.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21998_8_gram0)
    box21998_8_start_eq box21998_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
