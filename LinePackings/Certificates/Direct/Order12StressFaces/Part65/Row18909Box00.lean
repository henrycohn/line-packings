module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.box18909_0_gram164

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_0_gram17 : Tree 12 := .split 0 0x0 1 9 (78324704610392) box18909_0_gram18 box18909_0_gram43
private theorem box18909_0_gram17_checked : box18909_0_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram17_run box18909_0_gram17_left_eq box18909_0_gram17_right_eq box18909_0_gram18_checked box18909_0_gram43_checked

def box18909_0_gram1 : Tree 12 := .split 19 0x3210502182302130612042103210725321532130321021536052213032102153935150213210 3 9 (-95304122653226) box18909_0_gram2 box18909_0_gram17
private theorem box18909_0_gram1_checked : box18909_0_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram1_run box18909_0_gram1_left_eq box18909_0_gram1_right_eq box18909_0_gram2_checked box18909_0_gram17_checked

def box18909_0_gram75 : Tree 12 := .split 0 0x0 1 9 (78324704610392) box18909_0_gram76 box18909_0_gram101
private theorem box18909_0_gram75_checked : box18909_0_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram74_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram75_run box18909_0_gram75_left_eq box18909_0_gram75_right_eq box18909_0_gram76_checked box18909_0_gram101_checked

def box18909_0_gram148 : Tree 12 := .split 5 0x91747491917474919174 3 9 (-61246738316794) box18909_0_gram149 box18909_0_gram164
private theorem box18909_0_gram148_checked : box18909_0_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram144_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram148_run box18909_0_gram148_left_eq box18909_0_gram148_right_eq box18909_0_gram149_checked box18909_0_gram164_checked

def box18909_0_gram144 : Tree 12 := .split 0 0x0 1 9 (78324704610392) box18909_0_gram145 box18909_0_gram148
private theorem box18909_0_gram144_checked : box18909_0_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram74_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram144_run box18909_0_gram144_left_eq box18909_0_gram144_right_eq box18909_0_gram145_checked box18909_0_gram148_checked

def box18909_0_gram74 : Tree 12 := .split 0 0x0 5 9 (125473212053848) box18909_0_gram75 box18909_0_gram144
private theorem box18909_0_gram74_checked : box18909_0_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram52_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram74_run box18909_0_gram74_left_eq box18909_0_gram74_right_eq box18909_0_gram75_checked box18909_0_gram144_checked

def box18909_0_gram52 : Tree 12 := .split 16 0x4210321060525021213032102153213032102153823021303210215321303210 3 9 (-108883598559678) box18909_0_gram53 box18909_0_gram74
private theorem box18909_0_gram52_checked : box18909_0_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram52_run box18909_0_gram52_left_eq box18909_0_gram52_right_eq box18909_0_gram53_checked box18909_0_gram74_checked

def box18909_0_gram0 : Tree 12 := .split 20 0x2130321021532130321021533210215321303210215321303210a175215395713251438021303210 5 9 (46789105062251) box18909_0_gram1 box18909_0_gram52
private theorem box18909_0_gram0_checked : box18909_0_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_start = true :=
  Tree.checkToFrom_split_eq box18909_0_gram0_run box18909_0_gram0_left_eq box18909_0_gram0_right_eq box18909_0_gram1_checked box18909_0_gram52_checked

def box18909_0 : CoherenceTree 12 := .box box18909_0_gram0

theorem box18909_0_checked : box18909_0.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box18909_0_gram0)
    box18909_0_start_eq box18909_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
