module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.box29512_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.box29512_8_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.box29512_8_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.box29512_8_gram82

/-! # Gram checks for row 29512 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_8_gram38 : Tree 12 := .split 0 0x0 4 8 (-68451477373796) box29512_8_gram39 box29512_8_gram82
private theorem box29512_8_gram38_checked : box29512_8_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram38_run box29512_8_gram38_left_eq box29512_8_gram38_right_eq box29512_8_gram39_checked box29512_8_gram82_checked

def box29512_8_gram36 : Tree 12 := .split 0 0x0 0 8 (116833522949415) box29512_8_gram37 box29512_8_gram38
private theorem box29512_8_gram36_checked : box29512_8_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram36_run box29512_8_gram36_left_eq box29512_8_gram36_right_eq box29512_8_gram37_checked box29512_8_gram38_checked

def box29512_8_gram0 : Tree 12 := .split 10 0xa740a98654a3a153a04342703270734071407310 4 8 (-114671920349500) box29512_8_gram1 box29512_8_gram36
private theorem box29512_8_gram0_checked : box29512_8_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_start = true :=
  Tree.checkToFrom_split_eq box29512_8_gram0_run box29512_8_gram0_left_eq box29512_8_gram0_right_eq box29512_8_gram1_checked box29512_8_gram36_checked

def box29512_8 : CoherenceTree 12 := .box box29512_8_gram0

theorem box29512_8_checked : box29512_8.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box29512_8_gram0)
    box29512_8_start_eq box29512_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
