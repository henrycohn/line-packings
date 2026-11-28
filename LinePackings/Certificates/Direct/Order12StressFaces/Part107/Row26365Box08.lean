module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.box26365_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.box26365_8_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.box26365_8_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.box26365_8_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.box26365_8_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.box26365_8_gram84

/-! # Gram checks for row 26365 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_8_gram5 : Tree 12 := .split 0 0x0 2 9 (-184002584813056) box26365_8_gram6 box26365_8_gram21
private theorem box26365_8_gram5_checked : box26365_8_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram5_run box26365_8_gram5_left_eq box26365_8_gram5_right_eq box26365_8_gram6_checked box26365_8_gram21_checked

def box26365_8_gram3 : Tree 12 := .split 0 0x0 2 4 (-143245745537621) box26365_8_gram4 box26365_8_gram5
private theorem box26365_8_gram3_checked : box26365_8_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram3_run box26365_8_gram3_left_eq box26365_8_gram3_right_eq box26365_8_gram4_checked box26365_8_gram5_checked

def box26365_8_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-160892363325204) box26365_8_gram3 box26365_8_gram38
private theorem box26365_8_gram2_checked : box26365_8_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram2_run box26365_8_gram2_left_eq box26365_8_gram2_right_eq box26365_8_gram3_checked box26365_8_gram38_checked

def box26365_8_gram1 : Tree 12 := .split 0 0x0 2 4 (-108905586880380) box26365_8_gram2 box26365_8_gram63
private theorem box26365_8_gram1_checked : box26365_8_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram1_run box26365_8_gram1_left_eq box26365_8_gram1_right_eq box26365_8_gram2_checked box26365_8_gram63_checked

def box26365_8_gram0 : Tree 12 := .split 9 0x2160a3949043b382b0826081526180618531 2 9 (-114671920349500) box26365_8_gram1 box26365_8_gram84
private theorem box26365_8_gram0_checked : box26365_8_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_start = true :=
  Tree.checkToFrom_split_eq box26365_8_gram0_run box26365_8_gram0_left_eq box26365_8_gram0_right_eq box26365_8_gram1_checked box26365_8_gram84_checked

def box26365_8 : CoherenceTree 12 := .box box26365_8_gram0

theorem box26365_8_checked : box26365_8.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26365_8_gram0)
    box26365_8_start_eq box26365_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
