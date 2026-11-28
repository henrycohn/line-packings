module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.box19929_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.box19929_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.box19929_13_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.box19929_13_gram34

/-! # Gram checks for row 19929 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19929_13_gram3 : Tree 12 := .split 0 0x0 0 10 (-134004626997609) box19929_13_gram4 box19929_13_gram9
private theorem box19929_13_gram3_checked : box19929_13_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram3_run box19929_13_gram3_left_eq box19929_13_gram3_right_eq box19929_13_gram4_checked box19929_13_gram9_checked

def box19929_13_gram1 : Tree 12 := .split 43 0x3210a387a8732153615260323210a387a8b3a87321303210a387a8b3a873215363b221303210a387a873b253215321303210a387a8b3a873215365b221303210a387a8b3a873215321303210a387a873215321303210 0 7 (130871705199757) box19929_13_gram2 box19929_13_gram3
private theorem box19929_13_gram1_checked : box19929_13_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram1_run box19929_13_gram1_left_eq box19929_13_gram1_right_eq box19929_13_gram2_checked box19929_13_gram3_checked

def box19929_13_gram0 : Tree 12 := .split 39 0x2153a5322130321086b9b986a2b321532130321086b9a387b986a8b3a873b25321532130321086b9a387b986a8b321532130321021532130321086b963b8a897a387b265b0832153325175312130 0 10 (-60695497121192) box19929_13_gram1 box19929_13_gram34
private theorem box19929_13_gram0_checked : box19929_13_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_start = true :=
  Tree.checkToFrom_split_eq box19929_13_gram0_run box19929_13_gram0_left_eq box19929_13_gram0_right_eq box19929_13_gram1_checked box19929_13_gram34_checked

def box19929_13 : CoherenceTree 12 := .box box19929_13_gram0

theorem box19929_13_checked : box19929_13.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box19929_13_gram0)
    box19929_13_start_eq box19929_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
