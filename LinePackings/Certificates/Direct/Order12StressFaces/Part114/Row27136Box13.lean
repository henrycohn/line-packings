module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.box27136_13_gram110

/-! # Gram checks for row 27136 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_13_gram41 : Tree 12 := .split 0 0x0 4 7 (-68815223518294) box27136_13_gram42 box27136_13_gram51
private theorem box27136_13_gram41_checked : box27136_13_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram41_run box27136_13_gram41_left_eq box27136_13_gram41_right_eq box27136_13_gram42_checked box27136_13_gram51_checked

def box27136_13_gram40 : Tree 12 := .split 4 0x6497a1947194a974 3 7 (142481401950508) box27136_13_gram41 box27136_13_gram74
private theorem box27136_13_gram40_checked : box27136_13_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram40_run box27136_13_gram40_left_eq box27136_13_gram40_right_eq box27136_13_gram41_checked box27136_13_gram74_checked

def box27136_13_gram76 : Tree 12 := .split 4 0x8043847382738073 4 7 (-41393269240984) box27136_13_gram77 box27136_13_gram84
private theorem box27136_13_gram76_checked : box27136_13_gram76.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram76_run box27136_13_gram76_left_eq box27136_13_gram76_right_eq box27136_13_gram77_checked box27136_13_gram84_checked

def box27136_13_gram75 : Tree 12 := .split 0 0x0 3 7 (142481401950508) box27136_13_gram76 box27136_13_gram87
private theorem box27136_13_gram75_checked : box27136_13_gram75.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram75_run box27136_13_gram75_left_eq box27136_13_gram75_right_eq box27136_13_gram76_checked box27136_13_gram87_checked

def box27136_13_gram39 : Tree 12 := .split 0 0x0 4 7 (-55104246379639) box27136_13_gram40 box27136_13_gram75
private theorem box27136_13_gram39_checked : box27136_13_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram39_run box27136_13_gram39_left_eq box27136_13_gram39_right_eq box27136_13_gram40_checked box27136_13_gram75_checked

def box27136_13_gram38 : Tree 12 := .split 0 0x0 3 7 (164640929912196) box27136_13_gram39 box27136_13_gram110
private theorem box27136_13_gram38_checked : box27136_13_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram38_run box27136_13_gram38_left_eq box27136_13_gram38_right_eq box27136_13_gram39_checked box27136_13_gram110_checked

def box27136_13_gram36 : Tree 12 := .split 0 0x0 4 7 (-82526200656949) box27136_13_gram37 box27136_13_gram38
private theorem box27136_13_gram36_checked : box27136_13_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram36_run box27136_13_gram36_left_eq box27136_13_gram36_right_eq box27136_13_gram37_checked box27136_13_gram38_checked

def box27136_13_gram0 : Tree 12 := .split 13 0x21303210927676922130321092764297719454a3a04390412130 3 7 (120321873988820) box27136_13_gram1 box27136_13_gram36
private theorem box27136_13_gram0_checked : box27136_13_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_start = true :=
  Tree.checkToFrom_split_eq box27136_13_gram0_run box27136_13_gram0_left_eq box27136_13_gram0_right_eq box27136_13_gram1_checked box27136_13_gram36_checked

def box27136_13 : CoherenceTree 12 := .box box27136_13_gram0

theorem box27136_13_checked : box27136_13.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27136_13_gram0)
    box27136_13_start_eq box27136_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
