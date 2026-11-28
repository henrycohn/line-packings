module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.box21109_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.box21109_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.box21109_12_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.box21109_12_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.box21109_12_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.box21109_12_gram54

/-! # Gram checks for row 21109 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21109_12_gram5 : Tree 12 := .split 10 0x8043532184532153541032107385215353215021 0 7 (176249509441094) box21109_12_gram6 box21109_12_gram19
private theorem box21109_12_gram5_checked : box21109_12_gram5.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box21109_12_gram5_run box21109_12_gram5_left_eq box21109_12_gram5_right_eq box21109_12_gram6_checked box21109_12_gram19_checked

def box21109_12_gram44 : Tree 12 := .split 0 0x0 0 7 (192974183545266) box21109_12_gram45 box21109_12_gram54
private theorem box21109_12_gram44_checked : box21109_12_gram44.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram44_run box21109_12_gram44_left_eq box21109_12_gram44_right_eq box21109_12_gram45_checked box21109_12_gram54_checked

def box21109_12_gram38 : Tree 12 := .split 10 0x5410421032105021213032102130321021303210 0 7 (176249509441094) box21109_12_gram39 box21109_12_gram44
private theorem box21109_12_gram38_checked : box21109_12_gram38.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram38_run box21109_12_gram38_left_eq box21109_12_gram38_right_eq box21109_12_gram39_checked box21109_12_gram44_checked

def box21109_12_gram4 : Tree 12 := .split 0 0x0 1 2 (88202709898219) box21109_12_gram5 box21109_12_gram38
private theorem box21109_12_gram4_checked : box21109_12_gram4.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_12_gram4_run box21109_12_gram4_left_eq box21109_12_gram4_right_eq box21109_12_gram5_checked box21109_12_gram38_checked

def box21109_12_gram0 : Tree 12 := .split 22 0x54818041845354815410543250212130321021533210748573857185847592a3425321539043214063103210 0 7 (142800161232749) box21109_12_gram1 box21109_12_gram4
private theorem box21109_12_gram0_checked : box21109_12_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_start = true :=
  Tree.checkToFrom_split_eq box21109_12_gram0_run box21109_12_gram0_left_eq box21109_12_gram0_right_eq box21109_12_gram1_checked box21109_12_gram4_checked

def box21109_12 : CoherenceTree 12 := .box box21109_12_gram0

theorem box21109_12_checked : box21109_12.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21109_12_gram0)
    box21109_12_start_eq box21109_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
