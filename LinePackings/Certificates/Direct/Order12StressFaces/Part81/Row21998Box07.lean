module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07.box21998_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07.box21998_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07.box21998_7_gram28

/-! # Gram checks for row 21998 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_7_gram2 : Tree 12 := .split 16 0x3210b25321532130712032102153502121303210215321303210215321303210 2 8 (110827944760905) box21998_7_gram3 box21998_7_gram28
private theorem box21998_7_gram2_checked : box21998_7_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram2_run box21998_7_gram2_left_eq box21998_7_gram2_right_eq box21998_7_gram3_checked box21998_7_gram28_checked

def box21998_7_gram0 : Tree 12 := .split 16 0xb253215321303210215321303210215321303210b09321533251853121303210 0 8 (116139792878994) box21998_7_gram1 box21998_7_gram2
private theorem box21998_7_gram0_checked : box21998_7_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_start = true :=
  Tree.checkToFrom_split_eq box21998_7_gram0_run box21998_7_gram0_left_eq box21998_7_gram0_right_eq box21998_7_gram1_checked box21998_7_gram2_checked

def box21998_7 : CoherenceTree 12 := .box box21998_7_gram0

theorem box21998_7_checked : box21998_7.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21998_7_gram0)
    box21998_7_start_eq box21998_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
