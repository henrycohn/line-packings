module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.box27034_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.box27034_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.box27034_8_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.box27034_8_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.box27034_8_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.box27034_8_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.box27034_8_gram353
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.box27034_8_gram424

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_8_gram3 : Tree 12 := .split 0 0x0 4 6 (-114671920349500) box27034_8_gram4 box27034_8_gram77
private theorem box27034_8_gram3_checked : box27034_8_gram3.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram3_run box27034_8_gram3_left_eq box27034_8_gram3_right_eq box27034_8_gram4_checked box27034_8_gram77_checked

def box27034_8_gram1 : Tree 12 := .split 0 0x0 0 11 (-75475225325630) box27034_8_gram2 box27034_8_gram3
private theorem box27034_8_gram1_checked : box27034_8_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram1_run box27034_8_gram1_left_eq box27034_8_gram1_right_eq box27034_8_gram2_checked box27034_8_gram3_checked

def box27034_8_gram209 : Tree 12 := .split 1 0x6120 4 6 (-114671920349500) box27034_8_gram210 box27034_8_gram289
private theorem box27034_8_gram209_checked : box27034_8_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram119_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram209_run box27034_8_gram209_left_eq box27034_8_gram209_right_eq box27034_8_gram210_checked box27034_8_gram289_checked

def box27034_8_gram119 : Tree 12 := .split 0 0x0 0 6 (114671920349500) box27034_8_gram120 box27034_8_gram209
private theorem box27034_8_gram119_checked : box27034_8_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram118_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram119_run box27034_8_gram119_left_eq box27034_8_gram119_right_eq box27034_8_gram120_checked box27034_8_gram209_checked

def box27034_8_gram352 : Tree 12 := .split 0 0x0 0 6 (114671920349500) box27034_8_gram353 box27034_8_gram424
private theorem box27034_8_gram352_checked : box27034_8_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram118_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram352_run box27034_8_gram352_left_eq box27034_8_gram352_right_eq box27034_8_gram353_checked box27034_8_gram424_checked

def box27034_8_gram118 : Tree 12 := .split 0 0x0 0 11 (112916795758728) box27034_8_gram119 box27034_8_gram352
private theorem box27034_8_gram118_checked : box27034_8_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram118_run box27034_8_gram118_left_eq box27034_8_gram118_right_eq box27034_8_gram119_checked box27034_8_gram352_checked

def box27034_8_gram0 : Tree 12 := .split 7 0x321042302130321021303210b051 0 11 (18720785216549) box27034_8_gram1 box27034_8_gram118
private theorem box27034_8_gram0_checked : box27034_8_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_start = true :=
  Tree.checkToFrom_split_eq box27034_8_gram0_run box27034_8_gram0_left_eq box27034_8_gram0_right_eq box27034_8_gram1_checked box27034_8_gram118_checked

def box27034_8 : CoherenceTree 12 := .box box27034_8_gram0

theorem box27034_8_checked : box27034_8.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27034_8_gram0)
    box27034_8_start_eq box27034_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
