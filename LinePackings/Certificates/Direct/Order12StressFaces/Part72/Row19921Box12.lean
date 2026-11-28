module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.box19921_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.box19921_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.box19921_12_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.box19921_12_gram38

/-! # Gram checks for row 19921 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19921_12_gram3 : Tree 12 := .split 0 0x0 3 11 (-86954932784207) box19921_12_gram4 box19921_12_gram25
private theorem box19921_12_gram3_checked : box19921_12_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram3_run box19921_12_gram3_left_eq box19921_12_gram3_right_eq box19921_12_gram4_checked box19921_12_gram25_checked

def box19921_12_gram1 : Tree 12 := .split 13 0x4231502121303210215361522130321021532130321021533210 1 11 (70861200318567) box19921_12_gram2 box19921_12_gram3
private theorem box19921_12_gram1_checked : box19921_12_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram1_run box19921_12_gram1_left_eq box19921_12_gram1_right_eq box19921_12_gram2_checked box19921_12_gram3_checked

def box19921_12_gram0 : Tree 12 := .split 23 0xb3a721532130321021303210a3b7b3a7b2652153a3b74351425121303210b3a8215365b254714371325121303210 1 11 (115134239152676) box19921_12_gram1 box19921_12_gram38
private theorem box19921_12_gram0_checked : box19921_12_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_start = true :=
  Tree.checkToFrom_split_eq box19921_12_gram0_run box19921_12_gram0_left_eq box19921_12_gram0_right_eq box19921_12_gram1_checked box19921_12_gram38_checked

def box19921_12 : CoherenceTree 12 := .box box19921_12_gram0

theorem box19921_12_checked : box19921_12.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box19921_12_gram0)
    box19921_12_start_eq box19921_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
