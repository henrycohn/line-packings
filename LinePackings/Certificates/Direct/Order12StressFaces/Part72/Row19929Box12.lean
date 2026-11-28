module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.box19929_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.box19929_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.box19929_12_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.box19929_12_gram30

/-! # Gram checks for row 19929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19929_12_gram3 : Tree 12 := .split 4 0xa5b3a387a8b3a873 0 10 (-135646655983822) box19929_12_gram4 box19929_12_gram7
private theorem box19929_12_gram3_checked : box19929_12_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram3_run box19929_12_gram3_left_eq box19929_12_gram3_right_eq box19929_12_gram4_checked box19929_12_gram7_checked

def box19929_12_gram1 : Tree 12 := .split 36 0x21303210a387a8b3a873b25321536152603221303210a387a8b3a873215365b221303210a387a8b3215363b2502121303210a387a873b253215321303210a387a8b3215321303210 0 7 (131975134796098) box19929_12_gram2 box19929_12_gram3
private theorem box19929_12_gram1_checked : box19929_12_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram1_run box19929_12_gram1_left_eq box19929_12_gram1_right_eq box19929_12_gram2_checked box19929_12_gram3_checked

def box19929_12_gram0 : Tree 12 := .split 34 0x2153213032102153a5322130321086b9a387a8b3a2b3a873b253215321303210a387a8b3a87321532130321021532130321063b8a387b265a8b3b0832153325121303210 0 10 (-62919276313374) box19929_12_gram1 box19929_12_gram30
private theorem box19929_12_gram0_checked : box19929_12_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_start = true :=
  Tree.checkToFrom_split_eq box19929_12_gram0_run box19929_12_gram0_left_eq box19929_12_gram0_right_eq box19929_12_gram1_checked box19929_12_gram30_checked

def box19929_12 : CoherenceTree 12 := .box box19929_12_gram0

theorem box19929_12_checked : box19929_12.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19929_12_gram0)
    box19929_12_start_eq box19929_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
