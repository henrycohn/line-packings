module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.box21998_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.box21998_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.box21998_9_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.box21998_9_gram36

/-! # Gram checks for row 21998 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_9_gram3 : Tree 12 := .split 0 0x0 0 8 (162505405643904) box21998_9_gram4 box21998_9_gram11
private theorem box21998_9_gram3_checked : box21998_9_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram3_run box21998_9_gram3_left_eq box21998_9_gram3_right_eq box21998_9_gram4_checked box21998_9_gram11_checked

def box21998_9_gram2 : Tree 12 := .split 11 0xb132502121303210b253215321303210215321303210 2 8 (112750522659426) box21998_9_gram3 box21998_9_gram36
private theorem box21998_9_gram2_checked : box21998_9_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram2_run box21998_9_gram2_left_eq box21998_9_gram2_right_eq box21998_9_gram3_checked box21998_9_gram36_checked

def box21998_9_gram0 : Tree 12 := .split 18 0x9283b253215321303210215321303210215321303210b275b093b7532153325185312130 0 8 (117528569079968) box21998_9_gram1 box21998_9_gram2
private theorem box21998_9_gram0_checked : box21998_9_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_start = true :=
  Tree.checkToFrom_split_eq box21998_9_gram0_run box21998_9_gram0_left_eq box21998_9_gram0_right_eq box21998_9_gram1_checked box21998_9_gram2_checked

def box21998_9 : CoherenceTree 12 := .box box21998_9_gram0

theorem box21998_9_checked : box21998_9.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21998_9_gram0)
    box21998_9_start_eq box21998_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
