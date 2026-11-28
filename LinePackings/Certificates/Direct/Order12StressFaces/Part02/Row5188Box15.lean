module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.box5188_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.box5188_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.box5188_15_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.box5188_15_gram46

/-! # Gram checks for row 5188 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_15_gram11 : Tree 12 := .split 0 0x0 2 9 (72610256770087) box5188_15_gram12 box5188_15_gram33
private theorem box5188_15_gram11_checked : box5188_15_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram11_run box5188_15_gram11_left_eq box5188_15_gram11_right_eq box5188_15_gram12_checked box5188_15_gram33_checked

def box5188_15_gram1 : Tree 12 := .split 8 0x42102130321032612130321032612130 3 9 (-110331083674027) box5188_15_gram2 box5188_15_gram11
private theorem box5188_15_gram1_checked : box5188_15_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram1_run box5188_15_gram1_left_eq box5188_15_gram1_right_eq box5188_15_gram2_checked box5188_15_gram11_checked

def box5188_15_gram0 : Tree 12 := .split 11 0x3261403121303210437175a48374714365b243713261 2 9 (115344141586572) box5188_15_gram1 box5188_15_gram46
private theorem box5188_15_gram0_checked : box5188_15_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_start = true :=
  Tree.checkToFrom_split_eq box5188_15_gram0_run box5188_15_gram0_left_eq box5188_15_gram0_right_eq box5188_15_gram1_checked box5188_15_gram46_checked

def box5188_15 : CoherenceTree 12 := .box box5188_15_gram0

theorem box5188_15_checked : box5188_15.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5188_15_gram0)
    box5188_15_start_eq box5188_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
