module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.box5674_15_gram146

/-! # Gram checks for row 5674 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_15_gram1 : Tree 12 := .split 20 0x32102130321091623261213032106032326121303210326121303210326121303210326121303210 1 9 (109629557595389) box5674_15_gram2 box5674_15_gram37
private theorem box5674_15_gram1_checked : box5674_15_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram1_run box5674_15_gram1_left_eq box5674_15_gram1_right_eq box5674_15_gram2_checked box5674_15_gram37_checked

def box5674_15_gram44 : Tree 12 := .split 4 0x8041403180434391 7 9 (-97309804089542) box5674_15_gram45 box5674_15_gram58
private theorem box5674_15_gram44_checked : box5674_15_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram44_run box5674_15_gram44_left_eq box5674_15_gram44_right_eq box5674_15_gram45_checked box5674_15_gram58_checked

def box5674_15_gram43 : Tree 12 := .split 3 0x716376939063 1 9 (61360076819693) box5674_15_gram44 box5674_15_gram69
private theorem box5674_15_gram43_checked : box5674_15_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram43_run box5674_15_gram43_left_eq box5674_15_gram43_right_eq box5674_15_gram44_checked box5674_15_gram69_checked

def box5674_15_gram41 : Tree 12 := .split 0 0x0 3 9 (-170071022701363) box5674_15_gram42 box5674_15_gram43
private theorem box5674_15_gram41_checked : box5674_15_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram41_run box5674_15_gram41_left_eq box5674_15_gram41_right_eq box5674_15_gram42_checked box5674_15_gram43_checked

def box5674_15_gram40 : Tree 12 := .split 0 0x0 7 9 (-74831993377562) box5674_15_gram41 box5674_15_gram84
private theorem box5674_15_gram40_checked : box5674_15_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram40_run box5674_15_gram40_left_eq box5674_15_gram40_right_eq box5674_15_gram41_checked box5674_15_gram84_checked

def box5674_15_gram39 : Tree 12 := .split 0 0x0 3 9 (-130443187753286) box5674_15_gram40 box5674_15_gram95
private theorem box5674_15_gram39_checked : box5674_15_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram39_run box5674_15_gram39_left_eq box5674_15_gram39_right_eq box5674_15_gram40_checked box5674_15_gram95_checked

def box5674_15_gram38 : Tree 12 := .split 17 0x32109162723021303261213032103261213032106032326121303210326121303210 1 9 (109629557595389) box5674_15_gram39 box5674_15_gram146
private theorem box5674_15_gram38_checked : box5674_15_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram38_run box5674_15_gram38_left_eq box5674_15_gram38_right_eq box5674_15_gram39_checked box5674_15_gram146_checked

def box5674_15_gram0 : Tree 12 := .split 7 0x21303210b1636592326121303210 7 9 (-119787614801521) box5674_15_gram1 box5674_15_gram38
private theorem box5674_15_gram0_checked : box5674_15_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_start = true :=
  Tree.checkToFrom_split_eq box5674_15_gram0_run box5674_15_gram0_left_eq box5674_15_gram0_right_eq box5674_15_gram1_checked box5674_15_gram38_checked

def box5674_15 : CoherenceTree 12 := .box box5674_15_gram0

theorem box5674_15_checked : box5674_15.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5674_15_gram0)
    box5674_15_start_eq box5674_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
