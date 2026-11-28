module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.box27970_15_gram114

/-! # Gram checks for row 27970 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_15_gram4 : Tree 12 := .split 0 0x0 1 11 (55128903811904) box27970_15_gram5 box27970_15_gram24
private theorem box27970_15_gram4_checked : box27970_15_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram4_run box27970_15_gram4_left_eq box27970_15_gram4_right_eq box27970_15_gram5_checked box27970_15_gram24_checked

def box27970_15_gram2 : Tree 12 := .split 0 0x0 3 11 (-164743236225480) box27970_15_gram3 box27970_15_gram4
private theorem box27970_15_gram2_checked : box27970_15_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram2_run box27970_15_gram2_left_eq box27970_15_gram2_right_eq box27970_15_gram3_checked box27970_15_gram4_checked

def box27970_15_gram1 : Tree 12 := .split 1 0xb183 1 11 (80381435670207) box27970_15_gram2 box27970_15_gram37
private theorem box27970_15_gram1_checked : box27970_15_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram1_run box27970_15_gram1_left_eq box27970_15_gram1_right_eq box27970_15_gram2_checked box27970_15_gram37_checked

def box27970_15_gram41 : Tree 12 := .split 0 0x0 3 11 (-97309804089542) box27970_15_gram42 box27970_15_gram59
private theorem box27970_15_gram41_checked : box27970_15_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram41_run box27970_15_gram41_left_eq box27970_15_gram41_right_eq box27970_15_gram42_checked box27970_15_gram59_checked

def box27970_15_gram90 : Tree 12 := .split 1 0x43b8 1 11 (92944708016892) box27970_15_gram91 box27970_15_gram102
private theorem box27970_15_gram90_checked : box27970_15_gram90.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram90_run box27970_15_gram90_left_eq box27970_15_gram90_right_eq box27970_15_gram91_checked box27970_15_gram102_checked

def box27970_15_gram74 : Tree 12 := .split 1 0xb451 3 11 (-97309804089542) box27970_15_gram75 box27970_15_gram90
private theorem box27970_15_gram74_checked : box27970_15_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram74_run box27970_15_gram74_left_eq box27970_15_gram74_right_eq box27970_15_gram75_checked box27970_15_gram90_checked

def box27970_15_gram40 : Tree 12 := .split 0 0x0 1 11 (71921929329129) box27970_15_gram41 box27970_15_gram74
private theorem box27970_15_gram40_checked : box27970_15_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram40_run box27970_15_gram40_left_eq box27970_15_gram40_right_eq box27970_15_gram41_checked box27970_15_gram74_checked

def box27970_15_gram39 : Tree 12 := .split 0 0x0 3 11 (-74831993377562) box27970_15_gram40 box27970_15_gram113
private theorem box27970_15_gram39_checked : box27970_15_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram39_run box27970_15_gram39_left_eq box27970_15_gram39_right_eq box27970_15_gram40_checked box27970_15_gram113_checked

def box27970_15_gram38 : Tree 12 := .split 0 0x0 1 11 (113967486704656) box27970_15_gram39 box27970_15_gram114
private theorem box27970_15_gram38_checked : box27970_15_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram38_run box27970_15_gram38_left_eq box27970_15_gram38_right_eq box27970_15_gram39_checked box27970_15_gram114_checked

def box27970_15_gram0 : Tree 12 := .split 11 0x21303210213032102130321021303210a395b1958271 3 11 (-119787614801521) box27970_15_gram1 box27970_15_gram38
private theorem box27970_15_gram0_checked : box27970_15_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_start = true :=
  Tree.checkToFrom_split_eq box27970_15_gram0_run box27970_15_gram0_left_eq box27970_15_gram0_right_eq box27970_15_gram1_checked box27970_15_gram38_checked

def box27970_15 : CoherenceTree 12 := .box box27970_15_gram0

theorem box27970_15_checked : box27970_15.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27970_15_gram0)
    box27970_15_start_eq box27970_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
