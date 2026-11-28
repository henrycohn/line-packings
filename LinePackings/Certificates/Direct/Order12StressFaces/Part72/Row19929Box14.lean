module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.box19929_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.box19929_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.box19929_14_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.box19929_14_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.box19929_14_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.box19929_14_gram44

/-! # Gram checks for row 19929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19929_14_gram19 : Tree 12 := .split 0 0x0 0 10 (-95348121778087) box19929_14_gram20 box19929_14_gram33
private theorem box19929_14_gram19_checked : box19929_14_gram19.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram19_run box19929_14_gram19_left_eq box19929_14_gram19_right_eq box19929_14_gram20_checked box19929_14_gram33_checked

def box19929_14_gram11 : Tree 12 := .split 0 0x0 0 7 (169704248627220) box19929_14_gram12 box19929_14_gram19
private theorem box19929_14_gram11_checked : box19929_14_gram11.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram11_run box19929_14_gram11_left_eq box19929_14_gram11_right_eq box19929_14_gram12_checked box19929_14_gram19_checked

def box19929_14_gram3 : Tree 12 := .split 0 0x0 0 10 (-132320365960538) box19929_14_gram4 box19929_14_gram11
private theorem box19929_14_gram3_checked : box19929_14_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram3_run box19929_14_gram3_left_eq box19929_14_gram3_right_eq box19929_14_gram4_checked box19929_14_gram11_checked

def box19929_14_gram1 : Tree 12 := .split 26 0x6032a387a8b3a87363b261523210a387a8b3a873b253215321303210a387a873215365b221303210a387a8b32153213032102153 0 7 (129709639605001) box19929_14_gram2 box19929_14_gram3
private theorem box19929_14_gram1_checked : box19929_14_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram1_run box19929_14_gram1_left_eq box19929_14_gram1_right_eq box19929_14_gram2_checked box19929_14_gram3_checked

def box19929_14_gram0 : Tree 12 := .split 37 0xa532321086b9a387a2b3a873b25321303210a387b986a8b3a87321533210a387a8b3a87321532130321086b9a387a8b321532130321063b8a897a387b265a8b3b0832153325121303210 0 10 (-58375877595635) box19929_14_gram1 box19929_14_gram44
private theorem box19929_14_gram0_checked : box19929_14_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_start = true :=
  Tree.checkToFrom_split_eq box19929_14_gram0_run box19929_14_gram0_left_eq box19929_14_gram0_right_eq box19929_14_gram1_checked box19929_14_gram44_checked

def box19929_14 : CoherenceTree 12 := .box box19929_14_gram0

theorem box19929_14_checked : box19929_14.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box19929_14_gram0)
    box19929_14_start_eq box19929_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
