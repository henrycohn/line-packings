module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.box23068_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.box23068_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.box23068_8_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.box23068_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.box23068_8_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.box23068_8_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.box23068_8_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.box23068_8_gram56

/-! # Gram checks for row 23068 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_8_gram17 : Tree 12 := .split 4 0x71207032805185b1 0 5 (185612444268444) box23068_8_gram18 box23068_8_gram29
private theorem box23068_8_gram17_checked : box23068_8_gram17.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_8_gram17_run box23068_8_gram17_left_eq box23068_8_gram17_right_eq box23068_8_gram18_checked box23068_8_gram29_checked

def box23068_8_gram3 : Tree 12 := .split 0 0x0 1 11 (52132126667647) box23068_8_gram4 box23068_8_gram17
private theorem box23068_8_gram3_checked : box23068_8_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_8_gram3_run box23068_8_gram3_left_eq box23068_8_gram3_right_eq box23068_8_gram4_checked box23068_8_gram17_checked

def box23068_8_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 0 5 (164112082235980) box23068_8_gram2 box23068_8_gram3
private theorem box23068_8_gram1_checked : box23068_8_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_8_gram1_run box23068_8_gram1_left_eq box23068_8_gram1_right_eq box23068_8_gram2_checked box23068_8_gram3_checked

def box23068_8_gram41 : Tree 12 := .split 3 0x7120703285b1 0 5 (185612444268444) box23068_8_gram42 box23068_8_gram49
private theorem box23068_8_gram41_checked : box23068_8_gram41.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box23068_8_gram41_run box23068_8_gram41_left_eq box23068_8_gram41_right_eq box23068_8_gram42_checked box23068_8_gram49_checked

def box23068_8_gram40 : Tree 12 := .split 2 0x21535310 1 11 (110596981611388) box23068_8_gram41 box23068_8_gram56
private theorem box23068_8_gram40_checked : box23068_8_gram40.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box23068_8_gram40_run box23068_8_gram40_left_eq box23068_8_gram40_right_eq box23068_8_gram41_checked box23068_8_gram56_checked

def box23068_8_gram38 : Tree 12 := .split 17 0x21303210b18521535021213032102153213032102153213032102153ba8121303210 0 5 (164112082235980) box23068_8_gram39 box23068_8_gram40
private theorem box23068_8_gram38_checked : box23068_8_gram38.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_8_gram38_run box23068_8_gram38_left_eq box23068_8_gram38_right_eq box23068_8_gram39_checked box23068_8_gram40_checked

def box23068_8_gram0 : Tree 12 := .split 3 0xb481a5314390 1 11 (82033218937202) box23068_8_gram1 box23068_8_gram38
private theorem box23068_8_gram0_checked : box23068_8_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_start = true :=
  Tree.checkToFrom_split_eq box23068_8_gram0_run box23068_8_gram0_left_eq box23068_8_gram0_right_eq box23068_8_gram1_checked box23068_8_gram38_checked

def box23068_8 : CoherenceTree 12 := .box box23068_8_gram0

theorem box23068_8_checked : box23068_8.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23068_8_gram0)
    box23068_8_start_eq box23068_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
